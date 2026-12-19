#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
TicketHunter —— 12306 火车票 + 携程机票 统一抢票 / 监控脚本

功能概览
--------
1. train   查询 12306 指定日期的余票（真实调用 12306 余票接口）
2. flight  查询携程机票价格（用 Selenium 抓取页面 batchSearch 响应）
3. watch   按配置文件循环监控「火车票 + 机票」，命中条件后推送通知
4. book    尝试自动提交 12306 订单（实验性：需要已登录会话 + 常用联系人）

依赖
----
    pip install requests
    pip install selenium   # 只有查询机票 / watch 中包含机票任务时才需要

示例
----
    python tickethunter.py train  --date 2026-01-20 --from 北京 --to 上海
    python tickethunter.py flight --date 2026-01-20 --from 北京 --to 上海 --target 600
    python tickethunter.py watch  --config config.json
    python tickethunter.py book   --date 2026-01-20 --from 北京 --to 上海 --train G1 --seat 二等座 --login qr

说明：仅用于学习、研究与个人购票辅助，请遵守 12306 及各票务平台的使用条款。
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import hmac
import json
import logging
import os
import random
import re
import shutil
import smtplib
import sys
import tempfile
import threading
import time
import webbrowser
from dataclasses import dataclass, field, asdict
from datetime import date, datetime, timedelta, timezone
from email.header import Header
from email.mime.text import MIMEText
from email.utils import parsedate_to_datetime
from pathlib import Path
from typing import Any, Iterable
from urllib.parse import quote, unquote

# 优先使用脚本目录下随附的 _deps（如果存在），这样无需全局安装依赖也能运行
_BASE_DIR = os.path.dirname(os.path.abspath(__file__))
if getattr(sys, "frozen", False):
    _BASE_DIR = os.path.dirname(os.path.abspath(sys.executable))
_RESOURCE_DIR = getattr(sys, "_MEIPASS", _BASE_DIR)
_LOCAL_DEPS = os.path.join(_RESOURCE_DIR, "_deps")
if os.path.isdir(_LOCAL_DEPS) and _LOCAL_DEPS not in sys.path:
    sys.path.insert(0, _LOCAL_DEPS)
# Selenium Manager 的驱动缓存固定放在脚本目录，复用已下载的 msedgedriver / chromedriver
os.environ.setdefault("SE_CACHE_PATH", os.path.join(_BASE_DIR, "_selenium_cache"))

try:
    import requests
except ImportError:  # pragma: no cover
    sys.stderr.write("缺少依赖 requests，请先执行: pip install requests\n")
    raise SystemExit(1)

LOG = logging.getLogger("tickethunter")


def _safe_print(message: str) -> None:
    """避免 Windows 非 UTF-8 控制台因中文输出抛 UnicodeEncodeError。"""
    try:
        print(message, flush=True)
    except UnicodeEncodeError:
        try:
            print(message.encode("ascii", "backslashreplace").decode("ascii"), flush=True)
        except Exception:
            pass


BASE_12306 = "https://kyfw.12306.cn"
DEFAULT_UA = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)

# ---------------------------------------------------------------------------
# 12306 余票字段与席别映射
# 12306 leftTicket 返回的 result 每一行用 '|' 分隔，字段顺序见官方接口。
# ---------------------------------------------------------------------------
SEAT_INDEX: dict[str, int] = {
    "高级软卧": 21,   # gr_num
    "软卧": 23,       # rw_num
    "软座": 24,       # rz_num
    "特等座": 25,     # tz_num
    "无座": 26,       # wz_num
    "硬卧": 28,       # yw_num
    "硬座": 29,       # yz_num
    "二等座": 30,     # ze_num
    "一等座": 31,     # zy_num
    "商务座": 32,     # swz_num
    "动卧": 33,       # srrb_num
}

# 下单时使用的席别代码（passengerTicketStr 的 seatType 字段）
SEAT_CODES: dict[str, str] = {
    "商务座": "9",
    "特等座": "P",
    "一等座": "M",
    "二等座": "O",
    "高级软卧": "6",
    "软卧": "4",
    "动卧": "F",
    "硬卧": "3",
    "软座": "2",
    "硬座": "1",
    "无座": "W",
}

# 票种 -> 12306 查询/下单使用的 purpose_codes
TRAIN_TICKET_TYPES = ("成人票", "学生票", "儿童票")
TICKET_PURPOSE_CODES = {"成人票": "ADULT", "儿童票": "ADULT", "学生票": "0X00"}
TRAIN_TICKET_TYPE_CODES = {"成人票": "1", "学生票": "3", "儿童票": "2"}

# 座位关系偏好使用两排相对座位图：1A..1F / 2A..2F。
SEAT_LAYOUT_LETTERS = {"O": "ABCDF", "M": "ACDF", "D": "ACDF", "Q": "ACDF", "P": "ACF", "9": "AF"}
BERTH_SEAT_CODES = {"3", "4", "6", "F", "I", "J", "A"}
QUIET_SEAT_CODES = {"O"}


def build_passenger_strings(passengers: list[dict], seat_code: str) -> tuple[str, str]:
    """生成 12306 多乘车人所需的 passengerTicketStr / oldPassengerStr。

    passenger 字段沿用 getPassengerDTOs 的命名；ticket_type 是本次购买票种
    （1 成人 / 2 儿童 / 3 学生，留空时使用联系人本身类型）。
    """
    ticket_parts: list[str] = []
    old_parts: list[str] = []
    for passenger in passengers:
        passenger_type = str(passenger.get("passenger_type") or "1")
        ticket_type = str(passenger.get("ticket_type") or passenger_type)
        name = str(passenger.get("passenger_name") or "")
        id_type = str(passenger.get("passenger_id_type_code") or "1")
        id_no = str(passenger.get("passenger_id_no") or "")
        mobile = str(
            passenger.get("mobile") or passenger.get("phone")
            or passenger.get("mobile_no") or ""
        )
        all_enc = str(passenger.get("allEncStr") or passenger.get("allEncstr") or "")
        fields = [seat_code, "0", ticket_type, name, id_type, id_no, mobile, "N"]
        if all_enc:
            fields.append(all_enc)
        ticket_parts.append(",".join(fields))
        old_parts.append(f"{name},{id_type},{id_no},{passenger_type}_")
    return "_".join(ticket_parts), "".join(old_parts)


def quiet_carriage_available(html: str) -> bool:
    """12306 订单页用顶层 JS 变量 is_jy='Y' 表示当前列车支持静音车厢。"""
    if not isinstance(html, str):
        return False
    matches = re.findall(
        r"(?m)(?:^|[;{}])\s*(?:var|let|const)\s+is_jy\s*=\s*(['\"])([YN])\1\s*;",
        html,
    )
    return len(matches) == 1 and matches[0][1] == "Y"


def build_order_preference_fields(
    preferences: dict | None,
    seat_code: str,
    passenger_count: int,
    capabilities: dict,
    quiet_carriage_available: bool = False,
) -> tuple[dict, list[str]]:
    """根据用户偏好和 12306 返回的能力生成软偏好字段；不满足时降级并返回警告。"""
    preferences = preferences or {}
    fields = {"choose_Seats": "", "choose_seats": "", "seatDetailType": "000", "is_jy": "N"}
    warnings: list[str] = []
    count = max(1, min(5, int(passenger_count or 1)))

    positions = [str(x).strip().upper() for x in (preferences.get("seat_positions") or []) if str(x).strip()]
    if positions:
        allowed_letters = SEAT_LAYOUT_LETTERS.get(seat_code)
        allowed_types = str(capabilities.get("allowed_seat_types") or "")
        if not capabilities.get("can_choose_seats"):
            warnings.append("12306 未开放本次选座，已改为系统分配")
        elif not allowed_letters:
            warnings.append("当前席别不支持座位关系偏好，已改为系统分配")
        elif seat_code not in set(allowed_types):
            warnings.append("当前席别未开放选座偏好，已改为系统分配")
        elif len(positions) != count:
            warnings.append("已选座位关系数量与乘车人数不一致，已改为系统分配")
        elif count == 1 and any(pos.startswith("2") for pos in positions):
            warnings.append("单人只能使用第一排座位关系，已改为系统分配")
        elif any(
            not re.fullmatch(r"[12][ABCDF]", pos)
            or pos[1] not in allowed_letters
            for pos in positions
        ):
            warnings.append("座位关系包含当前席别不支持的位置，已改为系统分配")
        else:
            choose = "".join(sorted(positions))
            fields["choose_Seats"] = choose
            fields["choose_seats"] = choose

    berth = preferences.get("berth") or {}
    lower = max(0, int(berth.get("lower") or 0))
    middle = max(0, int(berth.get("middle") or 0))
    upper = max(0, int(berth.get("upper") or 0))
    if lower + middle + upper > 0:
        if lower + middle + upper != count:
            warnings.append("上/中/下铺数量之和与乘车人数不一致，已改为系统分配")
        elif seat_code not in BERTH_SEAT_CODES:
            warnings.append("当前席别不是卧铺，铺位偏好未启用")
        elif not capabilities.get("can_choose_beds"):
            warnings.append("12306 当前列车/席别未开放选铺，已改为系统分配")
        elif middle > 0 and not capabilities.get("can_choose_mid"):
            warnings.append("当前列车/席别不支持中铺偏好，已改为系统分配")
        else:
            fields["seatDetailType"] = f"{min(lower, 5)}{min(middle, 5)}{min(upper, 5)}"

    if preferences.get("quiet_carriage"):
        if seat_code in QUIET_SEAT_CODES and quiet_carriage_available:
            fields["is_jy"] = "Y"
        else:
            warnings.append("本次未启用静音车厢偏好，已按普通车厢分配")
    return fields, warnings

# yp_info_new 中价格段的席别代码 -> 中文席别名
PRICE_CODE_TO_SEAT = {
    "9": "商务座", "P": "特等座", "M": "一等座", "D": "优选一等座",
    "O": "二等座", "S": "二等包座", "6": "高级软卧", "A": "高级动卧",
    "4": "软卧", "I": "一等卧", "F": "动卧", "3": "硬卧", "J": "二等卧",
    "2": "软座", "1": "硬座", "W": "无座", "WZ": "无座", "H": "其他",
}
_PRICE_GROUP_RE = re.compile(r"^[0-9A-Za-z]\d{9}$")


def parse_train_prices(values: list[str]) -> dict[str, float]:
    """从 12306 余票行中解析各席别票价（元）。

    不同时期接口字段位置会变化，这里从第 30 个字段起扫描符合
    `席别代码 + 5位价格(0.1元) + 4位标记` 重复结构的字段。
    """
    price_field = ""
    for i in range(30, len(values)):
        field = values[i].strip()
        if not field or len(field) % 10 != 0 or len(field) <= len(price_field):
            continue
        groups = [field[j:j + 10] for j in range(0, len(field), 10)]
        if all(_PRICE_GROUP_RE.match(g) for g in groups):
            price_field = field
    prices: dict[str, float] = {}
    if not price_field:
        return prices
    for j in range(0, len(price_field), 10):
        group = price_field[j:j + 10]
        try:
            price = int(group[1:6]) / 10.0
            tail = int(group[6:10])
        except ValueError:
            continue
        code = group[0]
        if tail >= 3000:
            code = "W"
        name = PRICE_CODE_TO_SEAT.get(code)
        if name and (name not in prices or price < prices[name]):
            prices[name] = price
    return prices


def _reconfigure_stdout() -> None:
    """尽量让 Windows 控制台正常输出中文。"""
    for stream in (sys.stdout, sys.stderr):
        try:
            if hasattr(stream, "reconfigure"):
                stream.reconfigure(encoding="utf-8", errors="replace")
        except Exception:
            pass


# ---------------------------------------------------------------------------
# 通用工具
# ---------------------------------------------------------------------------
_WEEKDAYS = ["Mon", "Tue", "Wed", "Thu", "Fri", "Sat", "Sun"]
_MONTHS = ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]


def _js_date_string(date_str: str) -> str:
    """把 YYYY-MM-DD 转成 12306 旧版接口使用的 JS Date 字符串。"""
    dt = datetime.strptime(date_str, "%Y-%m-%d")
    return (
        f"{_WEEKDAYS[dt.weekday()]} {_MONTHS[dt.month - 1]} {dt.day:02d} {dt.year} "
        "00:00:00 GMT+0800 (中国标准时间)"
    )


PRESALE_DAYS = 15


def train_presale_info(
    date_s: str,
    now: datetime | None = None,
    sale_time: str = "",
    advance_seconds: int = 0,
    offset_seconds: float = 0.0,
) -> dict:
    """返回 12306 该日期的预售状态。

    sale_time 可指定开售时刻（HH:MM，默认 00:00），advance_seconds 表示提前多少秒
    开始预热查询；offset_seconds 为 12306 服务器时间与本机时间的偏差（秒）。
    """
    target = datetime.strptime(date_s, "%Y-%m-%d").date()
    sale_date = target - timedelta(days=PRESALE_DAYS - 1)
    hour, minute = 0, 0
    if sale_time:
        try:
            raw_time = str(sale_time).strip()
            if ":" in raw_time:
                hh, mm = raw_time.split(":", 1)
            elif len(raw_time) == 4 and raw_time.isdigit():
                hh, mm = raw_time[:2], raw_time[2:]
            else:
                raise ValueError("invalid sale_time")
            h, m = int(hh), int(mm)
            if 0 <= h <= 23 and 0 <= m <= 59:
                hour, minute = h, m
        except Exception:
            pass
    try:
        advance = max(0, int(advance_seconds or 0))
    except Exception:
        advance = 0
    if not sale_time:
        advance = 0
    sale_dt = datetime.combine(sale_date, datetime.min.time()) + timedelta(hours=hour, minutes=minute)
    ready_dt = sale_dt - timedelta(seconds=advance)
    current = now or datetime.now()
    if offset_seconds:
        current = current + timedelta(seconds=float(offset_seconds))
    days_until = (sale_date - current.date()).days
    seconds_until_ready = (ready_dt - current).total_seconds()
    return {
        "on_sale": seconds_until_ready <= 0,
        "sale_date": sale_date,
        "sale_time": f"{hour:02d}:{minute:02d}",
        "sale_datetime": sale_dt,
        "ready_datetime": ready_dt,
        "days_until": days_until,
        "seconds_until_ready": seconds_until_ready,
    }


# 开售抢票的阶梯频率：开售后 0~10 秒每 0.5 秒、10~30 秒每 1 秒、
# 30~120 秒每 2 秒、120~300 秒每 5 秒。最短 0.5 秒仍比 FairTicket 的
# 0.25 秒热查询保守，但比旧版 1/2/5 明显更快。
SALE_BURST_STAGES = ((10.0, 0.5), (30.0, 1.0), (120.0, 2.0), (300.0, 5.0))


def train_presale_plan(
    date_s: str,
    sale_time: str = "",
    advance_seconds: int = 0,
    offset_seconds: float = 0.0,
    base_interval: int = 30,
    sale_burst: bool = True,
    burst_profile: tuple[tuple[float, float], ...] | None = None,
    now: datetime | None = None,
) -> dict:
    """返回监控任务当前阶段与下一次查询延迟（秒）。

    phase:
      waiting  尚未进入预热窗口，query=False
      prewarm  已进入提前窗口但尚未真正开售；现在预热查一次，下一次卡在开售时刻
      burst    开售后阶梯冲刺窗口内（默认最长 300 秒）
      normal   普通轮询
    """
    info = train_presale_info(
        date_s, now=now, sale_time=sale_time,
        advance_seconds=advance_seconds, offset_seconds=offset_seconds,
    )
    current = (now or datetime.now()) + timedelta(seconds=float(offset_seconds or 0))
    base = max(2, int(base_interval or 30))
    stages = tuple(burst_profile) if burst_profile else SALE_BURST_STAGES
    sale_dt = info.get("sale_datetime")
    phase = "normal"
    query = True
    delay = float(base)
    if not info["on_sale"]:
        phase = "waiting"
        query = False
        wait_sec = max(0.0, float(info.get("seconds_until_ready") or 0.0))
        delay = 1800.0 if wait_sec > 1800 else max(1.0, wait_sec)
    elif sale_dt is not None and current < sale_dt:
        phase = "prewarm"
        delay = max(0.25, (sale_dt - current).total_seconds())
    elif sale_burst and sale_dt is not None:
        elapsed = (current - sale_dt).total_seconds()
        if elapsed >= 0:
            for until_seconds, gap_seconds in stages:
                if elapsed < float(until_seconds):
                    phase = "burst"
                    delay = float(min(base, max(0.25, float(gap_seconds))))
                    break
    result = dict(info)
    result.update({
        "query": query,
        "phase": phase,
        "next_delay": delay,
        "base_interval": base,
    })
    return result


def smart_train_dates(base_date: str, mode: str, today: date | None = None) -> list[str]:
    """生成智能抢票的备选日期；顺序即监控优先级，自动排除过去日期。"""
    base = datetime.strptime(base_date, "%Y-%m-%d").date()
    if mode == "base":
        offsets = [0]
    elif mode == "after2":
        offsets = [0, 1, 2]
    elif mode == "around1":
        offsets = [0, 1, -1]
    else:
        offsets = [0, 1, -1, 2, -2, 3, -3]
    floor = today or datetime.now().date()
    result: list[str] = []
    for offset in offsets:
        candidate = base + timedelta(days=offset)
        if candidate < floor:
            continue
        text = candidate.strftime("%Y-%m-%d")
        if text not in result:
            result.append(text)
    return result


def sale_time_hhmm(raw: str) -> str:
    """把 12306 的 sale_time（如 202612241545）转为每日起售时间 HH:MM。"""
    text = str(raw or "")
    if len(text) == 12 and text.isdigit():
        return f"{text[8:10]}:{text[10:12]}"
    return ""


def infer_station_sale_hhmm(trains: list[Train]) -> str:
    """从 12306 车次行里的 sale_time 推测车站每日起售时间（HH:MM）。"""
    counts: dict[str, int] = {}
    for train in trains:
        hhmm = sale_time_hhmm(getattr(train, "sale_time", ""))
        if hhmm:
            counts[hhmm] = counts.get(hhmm, 0) + 1
    if not counts:
        return ""
    return max(counts, key=counts.get)


def route_train_presale_blockers(
    leg_types: list[str], dates: list[str], now: datetime | None = None,
) -> list[dict]:
    """返回多段路线中尚未开售的火车段，供路线搜索提前给出明确提示。"""
    blockers: list[dict] = []
    for idx, (leg_type, date_s) in enumerate(zip(leg_types, dates), start=1):
        if leg_type != "train":
            continue
        try:
            info = train_presale_info(str(date_s), now=now)
        except Exception:
            continue
        if not info.get("on_sale"):
            sale_dt = info.get("sale_datetime")
            blockers.append({
                "leg": idx,
                "date": str(date_s),
                "sale_date": sale_dt.strftime("%Y-%m-%d") if sale_dt else "",
                "sale_datetime": sale_dt,
            })
    return blockers


def presale_wait_delay(remaining_seconds: float) -> float:
    """等待开售时的下一次唤醒延迟：确保能命中开售前 3 分钟、1 分钟两个维护点。"""
    remaining = max(0.0, float(remaining_seconds or 0.0))
    if remaining > 180.0:
        return max(0.2, remaining - 180.0 + 0.2)
    if remaining > 60.0:
        return max(0.2, remaining - 60.0 + 0.2)
    return max(0.2, remaining)


TRAIN_KIND_VALUES = ("全部", "高铁/动车", "普通列车")

# 多段路线模式：1 段直达（飞/铁）+ 2 段 4 种 + 3 段 8 种，共 14 种
MULTI_LEG_MODES = (
    "飞", "铁",
    "飞飞", "飞铁", "铁飞", "铁铁",
    "飞飞飞", "飞飞铁", "飞铁飞", "飞铁铁",
    "铁飞飞", "铁飞铁", "铁铁飞", "铁铁铁",
)


def train_kind_ok(code: str, kind: str = "全部") -> bool:
    """按车次编号区分高铁/动车（G/D/C）与普通列车。"""
    kind = (kind or "全部").strip()
    if kind in ("", "全部"):
        return True
    is_high = bool(code) and code[0].upper() in ("G", "D", "C")
    if kind in ("高铁/动车", "高铁", "动车"):
        return is_high
    if kind in ("普通列车", "普通", "火车"):
        return not is_high
    return True


def availability_ok(raw: str | None, allow_waitlist: bool = False, min_count: int = 1) -> bool:
    """判断 12306 席位余票字符串是否可购买。"""
    raw = (raw or "").strip()
    if raw in ("有", "充足"):
        return True
    if raw.isdigit():
        return int(raw) >= max(1, int(min_count))
    if allow_waitlist and "候补" in raw:
        return True
    # 有些版本会把候补标记成 "候补" / "可候补"
    return False


def is_waitlist_status(raw: str | None) -> bool:
    """余票字段是否只是候补（不是可直接提交普通订单的余票）。"""
    text = (raw or "").strip()
    if "候补" not in text:
        return False
    return not (text in ("有", "充足") or text.isdigit())


def split_csv(value: Any) -> list[str]:
    if value is None:
        return []
    if isinstance(value, (list, tuple)):
        return [str(x).strip() for x in value if str(x).strip()]
    return [x.strip() for x in str(value).replace("，", ",").split(",") if x.strip()]


def _cwidth(text: str) -> int:
    return sum(2 if ord(ch) > 127 else 1 for ch in str(text))


def _pad(text: Any, width: int) -> str:
    text = str(text)
    return text + " " * max(0, width - _cwidth(text))


def _format_table(headers: list[str], rows: list[list[str]]) -> str:
    table = [list(headers)] + [list(r) for r in rows]
    widths = [max(_cwidth(str(row[i])) for row in table) + 2 for i in range(len(headers))]
    lines = [
        "".join(_pad(str(v), w) for v, w in zip(row, widths)).rstrip()
        for row in table
    ]
    return "\n".join(lines)


def format_train_table(trains: list["Train"], seats: list[str]) -> str:
    headers = ["车次", "出发站", "出发", "到达站", "到达", "历时"] + list(seats)
    rows = [
        [t.code, t.from_station, t.start_time, t.to_station, t.arrive_time, t.duration]
        + [t.seats.get(s, "") for s in seats]
        for t in trains
    ]
    return _format_table(headers, rows)


def format_flight_table(flights: list[dict], limit: int = 20) -> str:
    headers = ["航班", "航司", "出发", "到达", "中转", "价格"]
    rows = [
        [
            f["flight_no"],
            f["airline"],
            f"{f['from']} {f['dep_time']}",
            f"{f['to']} {f['arr_time']}",
            str(f["transfers"]),
            f"{f['price']}元",
        ]
        for f in flights[:limit]
    ]
    return _format_table(headers, rows)


def load_json(path: str | Path) -> dict:
    # utf-8-sig：兼容 Windows 记事本 / PowerShell 写出的带 BOM 的 JSON
    return json.loads(Path(path).read_text(encoding="utf-8-sig"))


# ---------------------------------------------------------------------------
# 通知
# ---------------------------------------------------------------------------
class Notifier:
    """支持控制台、钉钉、企业微信、Server酱、SMTP 邮件、自定义 Webhook。"""

    def __init__(self, cfg: dict | None = None):
        self.cfg = cfg or {}
        self.console = self.cfg.get("console", True)

    def send(self, title: str, body: str = "") -> None:
        text = title if not body else f"{title}\n{body}"
        if self.console:
            try:
                print("\n" + "=" * 64, flush=True)
                print(text, flush=True)
                print("=" * 64, flush=True)
            except Exception:
                # pythonw 等无控制台环境，忽略控制台输出
                pass
        for name, fn in (
            ("钉钉", self._dingtalk),
            ("企业微信", self._wecom),
            ("ServerChan", self._serverchan),
            ("邮件", self._smtp),
            ("Webhook", self._webhook),
        ):
            try:
                fn(title, text)
            except Exception as exc:
                LOG.warning("%s 通知失败: %s", name, exc)

    # -- 各渠道 ---------------------------------------------------------
    def _dingtalk(self, title: str, text: str) -> None:
        c = self.cfg.get("dingtalk") or {}
        url = c.get("webhook")
        if not url:
            return
        secret = c.get("secret")
        if secret:
            ts = str(round(time.time() * 1000))
            string_to_sign = f"{ts}\n{secret}".encode("utf-8")
            sign = base64.b64encode(
                hmac.new(secret.encode("utf-8"), string_to_sign, hashlib.sha256).digest()
            ).decode("utf-8")
            url = f"{url}&timestamp={ts}&sign={quote(sign, safe='')}"
        requests.post(url, json={"msgtype": "text", "text": {"content": text}}, timeout=10).raise_for_status()

    def _wecom(self, title: str, text: str) -> None:
        c = self.cfg.get("wecom") or {}
        url = c.get("webhook")
        if not url:
            return
        requests.post(url, json={"msgtype": "text", "text": {"content": text}}, timeout=10).raise_for_status()

    def _serverchan(self, title: str, text: str) -> None:
        c = self.cfg.get("serverchan") or {}
        key = c.get("sendkey")
        if not key:
            return
        requests.post(
            f"https://sctapi.ftqq.com/{key}.send",
            data={"title": title, "desp": text},
            timeout=10,
        ).raise_for_status()

    def _smtp(self, title: str, text: str) -> None:
        c = self.cfg.get("smtp") or {}
        host, user, password, to = c.get("host"), c.get("user"), c.get("password"), c.get("to")
        if not (host and user and password and to):
            return
        port = int(c.get("port", 465))
        msg = MIMEText(text, "plain", "utf-8")
        msg["From"] = user
        msg["To"] = to
        msg["Subject"] = Header(title, "utf-8")
        recipients = [x.strip() for x in str(to).split(",") if x.strip()]
        if c.get("ssl", True):
            with smtplib.SMTP_SSL(host, port, timeout=20) as smtp:
                smtp.login(user, password)
                smtp.sendmail(user, recipients, msg.as_string())
        else:
            with smtplib.SMTP(host, port, timeout=20) as smtp:
                smtp.starttls()
                smtp.login(user, password)
                smtp.sendmail(user, recipients, msg.as_string())

    def _webhook(self, title: str, text: str) -> None:
        c = self.cfg.get("webhook") or {}
        url = c.get("url")
        if not url:
            return
        payload = {"title": title, "text": text}
        payload.update(c.get("extra") or {})
        requests.post(url, json=payload, timeout=10).raise_for_status()


# ---------------------------------------------------------------------------
# 状态（去重 + 上次低价）
# ---------------------------------------------------------------------------
class State:
    def __init__(self, path: str | Path):
        self.path = Path(path)
        self.data: dict = {}
        if self.path.exists():
            try:
                self.data = json.loads(self.path.read_text(encoding="utf-8-sig"))
            except Exception:
                self.data = {}

    def seen(self, task: str, sig: str) -> bool:
        return sig in (self.data.get("notified", {}).get(task, []))

    def mark(self, task: str, sig: str) -> None:
        bucket = self.data.setdefault("notified", {}).setdefault(task, [])
        if sig not in bucket:
            bucket.append(sig)
        if len(bucket) > 300:
            del bucket[:-300]
        self.save()

    def get_price(self, task: str) -> float | None:
        value = self.data.get("last_price", {}).get(task)
        return float(value) if value is not None else None

    def set_price(self, task: str, price: float) -> None:
        self.data.setdefault("last_price", {})[task] = float(price)
        self.save()

    def is_booked(self, task: str) -> bool:
        return bool(self.data.get("booked", {}).get(task))

    def get_booked_order_id(self, task: str) -> str:
        entry = self.data.get("booked", {}).get(task)
        return str(entry.get("order_id") or "") if isinstance(entry, dict) else ""

    def mark_booked(self, task: str, order_id: str = "") -> None:
        self.data.setdefault("booked", {})[task] = {
            "order_id": str(order_id),
            "time": time.strftime("%Y-%m-%d %H:%M:%S"),
        }
        bucket = self.data.get("uncertain")
        if isinstance(bucket, dict):
            bucket.pop(task, None)
        self.save()

    def is_uncertain(self, task: str) -> bool:
        return bool(self.data.get("uncertain", {}).get(task))

    def mark_uncertain(self, task: str, message: str = "") -> None:
        self.data.setdefault("uncertain", {})[task] = {
            "message": str(message),
            "time": time.strftime("%Y-%m-%d %H:%M:%S"),
        }
        self.save()

    def clear_uncertain(self, task: str) -> None:
        bucket = self.data.get("uncertain")
        if isinstance(bucket, dict) and task in bucket:
            bucket.pop(task, None)
            self.save()

    def save(self) -> None:
        try:
            self.path.write_text(json.dumps(self.data, ensure_ascii=False, indent=2), encoding="utf-8")
        except OSError as exc:
            LOG.warning("状态文件保存失败: %s", exc)


class QueryCacheClient:
    """在同一轮监控内合并相同区间的余票查询，减少重复请求。

    只缓存短暂 TTL 的成功结果；不同票种 purpose_codes 分开缓存。未命中的属性
    全部透传给真实客户端，因此可替代 Train12306 传给 handle_train_task。
    """

    def __init__(self, client, ttl: float = 0.35):
        self._client = client
        self._ttl = max(0.05, float(ttl))
        self._cache: dict[tuple, tuple[float, list]] = {}

    def query(
        self, date: str, from_code: str, to_code: str, purpose_codes: str = "ADULT",
    ) -> list[Train]:
        key = (str(date), str(from_code), str(to_code), str(purpose_codes))
        now = time.monotonic()
        cached = self._cache.get(key)
        if cached is not None and now - cached[0] <= self._ttl:
            LOG.debug("查询缓存命中: %s", key)
            return cached[1]
        result = self._client.query(date, from_code, to_code, purpose_codes)
        self._cache[key] = (now, result)
        if len(self._cache) > 32:
            cutoff = now - self._ttl
            self._cache = {
                k: v for k, v in self._cache.items() if v[0] >= cutoff
            }
        return result

    def __getattr__(self, name: str):
        return getattr(self._client, name)


# ---------------------------------------------------------------------------
# 12306 模型
# ---------------------------------------------------------------------------
@dataclass
class Train:
    train_no: str
    code: str
    from_station: str
    to_station: str
    start_time: str
    arrive_time: str
    duration: str
    can_web_buy: str
    seats: dict[str, str]
    secret_str: str = field(repr=False)
    location_code: str = ""
    from_station_no: str = ""
    to_station_no: str = ""
    seat_types: str = ""
    from_telecode: str = ""
    to_telecode: str = ""
    start_date: str = ""
    query_date: str = ""
    prices: dict[str, float] = field(default_factory=dict)
    sale_time: str = ""

    def avail_ok(self, seat: str, allow_waitlist: bool = False, min_count: int = 1) -> bool:
        return availability_ok(self.seats.get(seat, ""), allow_waitlist, min_count)

    def price_for(self, seat: str, ticket_type: str = "成人票") -> float | None:
        """按票种计算票价（学生/儿童为按 12306 规则估算，仅供组合评分参考）。"""
        adult = self.prices.get(seat)
        if adult is None:
            return None
        hard = self.prices.get("硬座")
        if ticket_type == "学生票":
            if seat == "二等座":
                return round(adult * 0.75, 1)
            if seat in ("硬座", "无座"):
                return round(adult * 0.5, 1)
            if seat == "硬卧":
                return round(adult - hard * 0.5, 1) if hard is not None else None
            return None
        if ticket_type == "儿童票":
            if seat in ("硬卧", "软卧", "高级软卧", "动卧", "一等卧", "二等卧", "高级动卧"):
                return round(adult - hard * 0.5, 1) if hard is not None else None
            return round(adult * 0.5, 1)
        return adult


# ---------------------------------------------------------------------------
# 12306 客户端
# ---------------------------------------------------------------------------
class Train12306:
    def __init__(self, user_agent: str | None = None, timeout: int = 15, stations_file: str | Path = "stations.json"):
        self.timeout = timeout
        self.stations_file = Path(stations_file)
        self.s = requests.Session()
        self.s.headers.update(
            {
                "User-Agent": user_agent or DEFAULT_UA,
                "Accept": "application/json, text/javascript, */*; q=0.01",
                "Accept-Language": "zh-CN,zh;q=0.9,en;q=0.8",
                "Origin": BASE_12306,
                "Referer": BASE_12306 + "/otn/leftTicket/init?linktypeid=dc",
                "X-Requested-With": "XMLHttpRequest",
            }
        )
        self._left_url: str | None = None
        self._stations: dict | None = None
        self.logged_in = False
        # 自动下单当前阶段，供监控判断失败后能否安全尝试下一个候选
        self._book_stage = ""
        # 由响应头 Date 估算的服务器时间偏差（server - local，秒），查询过程中持续微调
        self.clock_offset = 0.0
        self.clock_rtt: float | None = None

    def sync_clock(self, samples: int = 3, timeout: float | None = None) -> dict:
        """通过 12306 响应头 Date 估算服务器时间偏差（server - local，秒）。

        多次采样取 RTT 最小的一次；用于预售抢票时对齐开售时刻。
        """
        samples = max(1, min(7, int(samples or 1)))
        per_timeout = timeout if timeout is not None else max(3.0, min(10.0, float(self.timeout)))
        best: dict | None = None
        successes = 0
        for _ in range(samples):
            t0 = time.time()
            try:
                r = self.s.get(
                    BASE_12306 + "/otn/leftTicket/init",
                    params={"_": int(t0 * 1000), "linktypeid": "dc"},
                    timeout=per_timeout,
                )
            except Exception:
                continue
            t1 = time.time()
            raw = r.headers.get("Date") or r.headers.get("date")
            if not raw:
                continue
            try:
                server_dt = parsedate_to_datetime(raw)
                if server_dt.tzinfo is None:
                    server_dt = server_dt.replace(tzinfo=timezone.utc)
                server_ts = server_dt.timestamp()
            except Exception:
                continue
            successes += 1
            rtt = max(0.0, t1 - t0)
            offset = server_ts - (t0 + t1) / 2.0
            if best is None or rtt < best["rtt"]:
                best = {
                    "offset": round(offset, 3),
                    "rtt": round(rtt, 3),
                    "server_time": server_dt.isoformat(),
                }
        if best is None:
            raise RuntimeError("无法从 12306 响应头获取服务器时间")
        self.clock_offset = float(best["offset"])
        self.clock_rtt = float(best["rtt"])
        best["samples"] = successes
        best["local_time"] = datetime.now().isoformat(timespec="seconds")
        return best

    def _update_clock_from_response(self, response, t0: float, t1: float) -> None:
        """用普通查询响应的 Date 头低权重跟踪时钟漂移，不额外发校时请求。"""
        raw = response.headers.get("Date") or response.headers.get("date")
        if not raw:
            return
        try:
            server_dt = parsedate_to_datetime(raw)
            if server_dt.tzinfo is None:
                server_dt = server_dt.replace(tzinfo=timezone.utc)
            server_ts = server_dt.timestamp()
        except Exception:
            return
        rtt = max(0.0, float(t1) - float(t0))
        offset = server_ts - (float(t0) + float(t1)) / 2.0
        if self.clock_rtt is None:
            self.clock_offset = round(offset, 3)
            self.clock_rtt = rtt
            return
        # 高延迟响应不参与校时，避免把网络抖动当成时钟漂移。
        if rtt > max(0.5, self.clock_rtt * 4):
            return
        self.clock_offset = round(self.clock_offset * 0.85 + offset * 0.15, 3)
        if rtt < self.clock_rtt:
            self.clock_rtt = rtt

    # -- 车站数据库 ------------------------------------------------------
    def load_stations(self) -> dict:
        if self._stations is not None:
            return self._stations
        data = None
        if self.stations_file.exists():
            try:
                data = json.loads(self.stations_file.read_text(encoding="utf-8-sig"))
            except Exception:
                data = None
        if not data or "name_to_code" not in data:
            data = self._fetch_stations()
            if not data:
                raise RuntimeError("无法获取 12306 车站列表，请检查网络")
            try:
                self.stations_file.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
            except OSError:
                pass
        self._stations = data
        return data

    def _fetch_stations(self) -> dict | None:
        text = None
        candidates = [
            BASE_12306 + "/otn/resources/js/framework/station_name.js",
            "https://www.12306.cn/otn/resources/js/framework/station_name.js",
        ]
        for url in candidates:
            try:
                r = self.s.get(url, timeout=self.timeout)
                if r.status_code == 200 and "station_names" in r.text:
                    text = r.text
                    break
            except requests.RequestException:
                continue
        if text is None:
            # 备用：从 www.12306.cn/index/ 页面找到 station_name 脚本路径
            try:
                r = self.s.get("https://www.12306.cn/index/", timeout=self.timeout)
                m = re.search(r"['\"]([^'\"]*station_name[^'\"]*\.js)['\"]", r.text)
                if m:
                    path = m.group(1)
                    if path.startswith("./"):
                        path = path[1:]
                    url = "https://www.12306.cn" + (path if path.startswith("/") else "/" + path)
                    r = self.s.get(url, timeout=self.timeout)
                    if "station_names" in r.text:
                        text = r.text
            except requests.RequestException:
                text = None
        if not text:
            return None
        m = re.search(r"station_names\s*=\s*'([^']+)'", text)
        if not m:
            return None
        name_to_code: dict[str, str] = {}
        code_to_name: dict[str, str] = {}
        for entry in m.group(1).split("@"):
            if not entry:
                continue
            parts = entry.split("|")
            if len(parts) < 3:
                continue
            name, code = parts[1].strip(), parts[2].strip()
            if not name or not code:
                continue
            name_to_code.setdefault(name, code)
            if len(parts) > 3 and parts[3]:
                name_to_code.setdefault(parts[3].strip(), code)
            if len(parts) > 4 and parts[4]:
                name_to_code.setdefault(parts[4].strip(), code)
            code_to_name.setdefault(code, name)
        return {"name_to_code": name_to_code, "code_to_name": code_to_name}

    def station_code(self, name: str) -> str:
        name = (name or "").strip()
        if not name:
            raise ValueError("车站名不能为空")
        data = self.load_stations()
        code_to_name = data["code_to_name"]
        name_to_code = data["name_to_code"]
        candidate = name.upper()
        if candidate in code_to_name:
            return candidate
        if name in name_to_code:
            return name_to_code[name]
        stripped = name[:-1] if name.endswith("站") else name
        if stripped in name_to_code:
            return name_to_code[stripped]
        if stripped.upper() in code_to_name:
            return stripped.upper()
        raise ValueError(f"找不到车站: {name}")

    # -- 余票查询 --------------------------------------------------------
    def _left_ticket_url(self) -> str:
        if self._left_url:
            return self._left_url
        candidate = None
        try:
            r = self.s.get(BASE_12306 + "/otn/leftTicket/init?linktypeid=dc", timeout=self.timeout)
            m = re.search(r"CLeftTicketUrl\s*=\s*['\"]([^'\"]+)['\"]", r.text)
            if m:
                candidate = m.group(1)
        except requests.RequestException:
            candidate = None
        self._left_url = candidate or "leftTicket/query"
        return self._left_url

    def query(self, date: str, from_code: str, to_code: str, purpose_codes: str = "ADULT") -> list[Train]:
        url = BASE_12306 + "/otn/" + self._left_ticket_url().lstrip("/")
        params = {
            "leftTicketDTO.train_date": date,
            "leftTicketDTO.from_station": from_code,
            "leftTicketDTO.to_station": to_code,
            "purpose_codes": purpose_codes,
        }
        t0 = time.time()
        r = self.s.get(url, params=params, timeout=self.timeout)
        t1 = time.time()
        self._update_clock_from_response(r, t0, t1)
        try:
            payload = r.json()
        except ValueError as exc:
            try:
                body_text = r.content.decode("utf-8")
            except Exception:
                body_text = r.text or ""
            body = re.sub(r"\s+", " ", body_text).strip()
            if "<html" in body.lower() or "doctype" in body.lower():
                m = re.search(r"<title[^>]*>(.*?)</title>", body, re.I | re.S)
                title = re.sub(r"<[^>]+>", "", m.group(1)).strip() if m else ""
                hint = "12306 返回了网页而不是数据：可能日期超出预售期、需要重新登录或被风控。"
                if title:
                    hint += f"页面标题：{title[:60]}。"
                hint += "火车日期需在 12306 预售期内（通常 15 天，含当天）。"
                raise RuntimeError(hint) from exc
            raise RuntimeError(
                f"12306 返回的不是 JSON（可能被风控拦截或接口已变更），"
                f"HTTP {r.status_code}: {body[:120]}"
            ) from exc
        if payload.get("c_url"):
            self._left_url = payload["c_url"]
            return self.query(date, from_code, to_code, purpose_codes=purpose_codes)
        data = payload.get("data")
        if isinstance(data, str):
            raise RuntimeError(f"12306 查询失败: {data}")
        if not payload.get("status") or not isinstance(data, dict):
            raise RuntimeError(
                f"12306 查询失败: {payload.get('messages') or payload.get('msg') or payload}"
            )
        rows = data.get("result") or []
        station_map = dict(self.load_stations()["code_to_name"])
        station_map.update(data.get("map") or {})
        trains: list[Train] = []
        for row in rows:
            t = self._parse_train(row, station_map)
            if t:
                t.query_date = date
                trains.append(t)
        return trains

    def _parse_train(self, row: str, station_map: dict[str, str]) -> Train | None:
        v = row.split("|")

        def at(i: int) -> str:
            return v[i].strip() if 0 <= i < len(v) else ""

        if not at(3):
            return None
        seats = {name: at(idx) for name, idx in SEAT_INDEX.items()}
        return Train(
            train_no=at(2),
            code=at(3),
            from_station=station_map.get(at(6), at(6)),
            to_station=station_map.get(at(7), at(7)),
            start_time=at(8),
            arrive_time=at(9),
            duration=at(10),
            can_web_buy=at(11),
            seats=seats,
            secret_str=at(0),
            location_code=at(15),
            from_station_no=at(16),
            to_station_no=at(17),
            seat_types=at(35),
            from_telecode=at(6),
            to_telecode=at(7),
            start_date=at(13),
            prices=parse_train_prices(v),
            sale_time=at(55),
        )

    def booking_url(self, train: Train, date: str, seat: str = "") -> str:
        return (
            "https://kyfw.12306.cn/otn/leftTicket/init?linktypeid=dc"
            f"&fs={quote(train.from_station)},{train.from_telecode}"
            f"&ts={quote(train.to_station)},{train.to_telecode}"
            f"&date={date}&flag=N,N,Y"
        )

    # -- 登录 ------------------------------------------------------------
    def is_logged_in(self) -> bool:
        try:
            r = self.s.post(BASE_12306 + "/otn/login/checkUser", data={"_json_att": ""}, timeout=self.timeout)
            return bool((r.json().get("data") or {}).get("flag"))
        except Exception:
            return False

    def load_cookies(self, path: str | Path) -> None:
        raw = Path(path).read_text(encoding="utf-8")
        data = json.loads(raw)
        if isinstance(data, dict) and "cookies" in data:
            data = data["cookies"]
        if isinstance(data, dict):
            data = [{"name": k, "value": v} for k, v in data.items()]
        for c in data:
            name, value = c.get("name"), c.get("value")
            if not name or value is None:
                continue
            self.s.cookies.set(
                name,
                str(value),
                domain=c.get("domain") or ".12306.cn",
                path=c.get("path") or "/",
            )
        LOG.info("已从 %s 载入 %d 个 cookie", path, len(data))

    def login_by_qr(self, qr_path: str | Path = "12306_qr.png", timeout: int = 180) -> None:
        """用 12306 App 扫码登录；二维码会保存为图片并等待扫码。"""
        login_page = BASE_12306 + "/otn/resources/login.html"
        qr_headers = {"Referer": login_page}
        passport_headers = {
            "Referer": BASE_12306 + "/otn/passport?redirect=/otn/login/userLogin",
        }
        try:
            self.s.get(login_page, timeout=self.timeout)
        except requests.RequestException:
            pass

        def create_qr() -> tuple[str, bytes]:
            last_error = ""
            for attempt in range(3):
                try:
                    r = self.s.post(
                        BASE_12306 + "/passport/web/create-qr64",
                        data={"appid": "otn"},
                        headers=qr_headers,
                        timeout=self.timeout,
                    )
                    j = self._response_json(r, "获取登录二维码")
                    if str(j.get("result_code")) == "0":
                        uuid = str(j.get("uuid") or "")
                        image = str(j.get("image") or "")
                        if uuid and image:
                            try:
                                return uuid, base64.b64decode(image)
                            except Exception as exc:
                                last_error = f"二维码图片解码失败: {exc}"
                        else:
                            last_error = "返回缺少 uuid/image"
                    else:
                        last_error = str(j.get("result_message") or j.get("msg") or j)
                except (requests.RequestException, RuntimeError) as exc:
                    last_error = str(exc)
                if attempt < 2:
                    time.sleep(2)
            raise RuntimeError(f"获取登录二维码失败（已重试 3 次）: {last_error}")

        def write_qr(uuid: str, image: bytes) -> None:
            Path(qr_path).write_bytes(image)
            _safe_print(
                f"[12306] 请用 12306 App 扫码登录；二维码已保存到: {Path(qr_path).resolve()}"
            )

        uuid, image = create_qr()
        write_qr(uuid, image)
        deadline = time.time() + timeout
        scanned_notified = False
        while time.time() < deadline:
            try:
                r = self.s.get(
                    BASE_12306 + "/passport/web/checkqr",
                    params={"uuid": uuid, "appid": "otn"},
                    headers=qr_headers,
                    timeout=self.timeout,
                )
                j = self._response_json(r, "检查二维码")
            except (requests.RequestException, RuntimeError):
                time.sleep(2)
                continue
            code = str(j.get("result_code"))
            if code == "2":
                break
            if code == "3":
                try:
                    uuid, image = create_qr()
                except RuntimeError as exc:
                    raise RuntimeError(f"二维码已过期，自动刷新失败: {exc}") from exc
                write_qr(uuid, image)
                _safe_print("[12306] 二维码已自动刷新，请重新扫码")
                scanned_notified = False
                continue
            if code == "1" and not scanned_notified:
                scanned_notified = True
                _safe_print("[12306] 已扫码，请在 12306 App 中确认登录")
            time.sleep(2)
        else:
            raise TimeoutError("等待扫码登录超时")

        last_error = ""
        newapptk = ""
        for attempt in range(3):
            try:
                r = self.s.post(
                    BASE_12306 + "/passport/web/auth/uamtk",
                    data={"appid": "otn"},
                    headers=passport_headers,
                    timeout=self.timeout,
                )
                j = self._response_json(r, "换取登录凭证")
                newapptk = str(j.get("newapptk") or j.get("apptk") or "")
                if newapptk:
                    break
                last_error = str(j.get("result_message") or j.get("msg") or "未返回 newapptk")
            except (requests.RequestException, RuntimeError) as exc:
                last_error = str(exc)
            if attempt < 2:
                time.sleep(2)
        else:
            raise RuntimeError(f"扫码成功但换取登录凭证失败（已重试 3 次）: {last_error}")
        try:
            r = self.s.post(
                BASE_12306 + "/otn/uamauthclient",
                data={"tk": newapptk},
                headers=passport_headers,
                timeout=self.timeout,
            )
            LOG.info("uamauthclient: %s", r.text[:200])
        except requests.RequestException:
            pass
        try:
            self.s.get(BASE_12306 + "/otn/index/initMy12306", timeout=self.timeout)
        except requests.RequestException:
            pass
        self.logged_in = False
        for _ in range(3):
            if self.is_logged_in():
                self.logged_in = True
                break
            time.sleep(0.5)
        if not self.logged_in:
            raise RuntimeError(
                "扫码完成但登录态未确认；请重新扫码，或改用「导入 Cookie 文件」方式登录"
            )

    # -- 订单 ------------------------------------------------------------
    def get_passenger_list(self, timeout: float | None = None) -> list[dict]:
        """读取当前登录账号的常用联系人（不需要订单流程的 REPEAT_SUBMIT_TOKEN）。"""
        try:
            r = self.s.post(
                BASE_12306 + "/otn/confirmPassenger/getPassengerDTOs",
                data={"_json_att": ""},
                timeout=timeout or self.timeout,
            )
        except requests.RequestException as exc:
            raise RuntimeError(f"读取乘车人失败（网络错误）: {exc}") from exc
        try:
            j = r.json()
        except ValueError as exc:
            raise RuntimeError("读取乘车人失败：12306 返回了非 JSON 页面（可能未登录或被风控）") from exc
        if not isinstance(j, dict) or j.get("status", True) is not True:
            msg = j.get("messages") or j.get("msg") if isinstance(j, dict) else ""
            raise RuntimeError(f"读取乘车人失败: {msg or '请检查登录状态'}")
        data = j.get("data") or {}
        raw = data.get("normal_passengers") if isinstance(data, dict) else None
        if not isinstance(raw, list):
            raise RuntimeError("读取乘车人失败：返回格式异常或登录已失效")
        result: list[dict] = []
        for item in raw:
            if not isinstance(item, dict):
                continue
            if not str(item.get("passenger_name") or "").strip():
                continue
            result.append(dict(item))
        if not result:
            raise RuntimeError("账号下没有可用的常用乘车人")
        return result

    def get_passengers(self, token: str) -> list[dict]:
        r = self.s.post(
            BASE_12306 + "/otn/confirmPassenger/getPassengerDTOs",
            data={"_json_att": "", "REPEAT_SUBMIT_TOKEN": token},
            timeout=self.timeout,
        )
        j = r.json()
        data = j.get("data") or {}
        passengers = data.get("normal_passengers") if isinstance(data, dict) else None
        if not passengers:
            msg = j.get("messages") or (data.get("exMsg") if isinstance(data, dict) else "") or j
            raise RuntimeError(f"获取常用联系人失败: {msg}")
        return passengers

    def _response_json(self, response: requests.Response, action: str) -> dict:
        """把 12306 非 JSON/空响应转成用户能理解的错误，避免暴露 JSONDecodeError。"""
        try:
            data = response.json()
        except ValueError as exc:
            ctype = response.headers.get("content-type") or "未知类型"
            hint = "可能触发了 12306 风控或接口临时波动"
            raise RuntimeError(
                f"{action}失败：12306 返回了非 JSON 内容（HTTP {response.status_code}，{ctype}，{hint}）。"
                "请稍后重试、切换网络，或在浏览器完成验证后导入 Cookie 文件。"
            ) from exc
        if not isinstance(data, dict):
            raise RuntimeError(f"{action}失败：12306 返回格式异常")
        return data

    def _post_json(self, path: str, data: dict, referer: str | None = None) -> dict:
        headers = {"Referer": referer or BASE_12306 + "/otn/leftTicket/init?linktypeid=dc"}
        r = self.s.post(BASE_12306 + path, data=data, headers=headers, timeout=self.timeout)
        try:
            return r.json()
        except ValueError as exc:
            raise RuntimeError(f"12306 {path} 返回非 JSON，HTTP {r.status_code}: {r.text[:200]}") from exc

    def book(
        self,
        date: str,
        train: Train,
        seat_name: str,
        passenger_name: str = "",
        passenger_id: str = "",
        wait_timeout: int = 120,
        purpose_codes: str = "ADULT",
        passengers: list[dict] | None = None,
        preferences: dict | None = None,
    ) -> str:
        """尝试自动提交 12306 订单。成功返回订单号；需在 30 分钟内自行支付。

        passengers 不为空时按多乘车人提交（最多 5 人）；否则沿用 passenger_name /
        passenger_id 的单乘客逻辑。preferences 支持 seat_positions / berth / quiet_carriage，
        12306 当前列车不支持时会自动降级为系统分配。
        purpose_codes: 成人/儿童用 ADULT，学生票用 0X00（乘车人需为学生且已核验资质）。
        """
        seat_code = SEAT_CODES.get(seat_name)
        if not seat_code:
            raise ValueError(f"自动下单暂不支持席别「{seat_name}」，支持: {', '.join(SEAT_CODES)}")

        # 1) 提交订单请求
        self._book_stage = "submitOrderRequest"
        req_data = {
            "secretStr": unquote(train.secret_str),
            "train_date": date,
            "backTrainDate": date,
            "tour_flag": "dc",
            "purpose_codes": purpose_codes,
            "query_train_date": date,
            "train_no": train.train_no,
            "from_station_telecode": train.from_telecode,
            "to_station_telecode": train.to_telecode,
            "from_station_no": train.from_station_no,
            "to_station_no": train.to_station_no,
            "seat_types": train.seat_types,
            "query_from_station_name": train.from_station,
            "query_to_station_name": train.to_station,
            "undefined": "",
        }
        j = self._post_json("/otn/leftTicket/submitOrderRequest", req_data)
        if not j.get("status"):
            raise RuntimeError(f"提交订单请求失败: {j.get('messages') or j.get('msg') or j}")
        LOG.info("submitOrderRequest 成功: %s", j.get("data"))

        # 2) initDc 拿到 token 与订单表单
        self._book_stage = "initDc"
        r = self.s.get(BASE_12306 + "/otn/confirmPassenger/initDc", params={"_json_att": ""}, timeout=self.timeout)
        html = r.text
        m = re.search(r"globalRepeatSubmitToken\s*=\s*'([^']+)'", html)
        if not m:
            raise RuntimeError("initDc 未找到 REPEAT_SUBMIT_TOKEN（登录态可能已失效）")
        token = m.group(1)
        form: dict = {}
        m = re.search(r"var\s+ticketInfoForPassengerForm\s*=\s*(\{.*?\})\s*;", html, re.S)
        if m:
            raw = m.group(1)
            try:
                form = json.loads(raw)
            except json.JSONDecodeError:
                try:
                    form = json.loads(raw.replace("'", '"'))
                except json.JSONDecodeError:
                    form = {}
        key_check_isChange = form.get("key_check_isChange")
        left_ticket_str = form.get("leftTicketStr")
        train_location = form.get("train_location") or train.location_code
        if not (key_check_isChange and left_ticket_str):
            raise RuntimeError("initDc 表单缺少 key_check_isChange / leftTicketStr，无法继续")

        # 3) 选取乘车人
        self._book_stage = "passengers"
        if passengers:
            selected = [dict(p) for p in passengers]
            if not (1 <= len(selected) <= 5):
                raise RuntimeError("一次订单支持 1~5 位乘车人")
            for p in selected:
                if not p.get("passenger_name") or not p.get("passenger_id_no"):
                    raise RuntimeError("乘车人姓名或证件号缺失")
                if not p.get("passenger_type"):
                    p["passenger_type"] = "1"
            ticket_codes = [
                str(p.get("ticket_type") or p.get("passenger_type") or "1") for p in selected
            ]
            purpose_codes = "0X00" if all(code == "3" for code in ticket_codes) else "ADULT"
        else:
            all_passengers = self.get_passengers(token)
            selected = []
            for p in all_passengers:
                if passenger_id and p.get("passenger_id_no") == passenger_id:
                    selected.append(p)
                elif not passenger_id and passenger_name and p.get("passenger_name") == passenger_name:
                    selected.append(p)
            if not selected:
                if passenger_name or passenger_id:
                    raise RuntimeError("没有匹配的常用联系人（姓名/证件号需与 12306 常用联系人一致）")
                selected = [all_passengers[0]]
        passenger_ticket_str, old_passenger_str = build_passenger_strings(selected, seat_code)
        LOG.info(
            "乘客: %s，席别: %s(%s)",
            "、".join(str(p.get("passenger_name") or "") for p in selected),
            seat_name, seat_code,
        )

        # 4) 校验订单信息
        self._book_stage = "checkOrderInfo"
        check_data = {
            "bed_level_order_num": "000000000000000000000000000000",
            "passengerTicketStr": passenger_ticket_str,
            "oldPassengerStr": old_passenger_str,
            "tour_flag": "dc",
            "randCode": "",
            "cancel_flag": "2",
            "whatMinute": "",
            "whatsSelect": "1",
            "sessionId": "",
            "sig": "",
            "scene": "nc_login",
            "_json_att": "",
            "REPEAT_SUBMIT_TOKEN": token,
        }
        j = self._post_json(
            "/otn/confirmPassenger/checkOrderInfo",
            check_data,
            referer=BASE_12306 + "/otn/confirmPassenger/initDc",
        )
        cd = j.get("data") or {}
        if not cd.get("submitStatus"):
            raise RuntimeError(f"checkOrderInfo 未通过: {cd.get('errMsg') or j.get('messages') or j}")
        need_code = cd.get("ifShowPassCode") == "Y"
        LOG.info("checkOrderInfo 通过（ifShowPassCode=%s）", "Y" if need_code else "N")
        capabilities = {
            "can_choose_seats": str(cd.get("canChooseSeats") or "").upper() == "Y",
            "allowed_seat_types": str(cd.get("choose_Seats") or ""),
            "can_choose_beds": str(cd.get("canChooseBeds") or "").upper() == "Y",
            "can_choose_mid": str(cd.get("isCanChooseMid") or "").upper() == "Y",
        }
        quiet_available = quiet_carriage_available(html)
        preference_fields, preference_warnings = build_order_preference_fields(
            preferences, seat_code, len(selected), capabilities, quiet_available
        )
        for warning in preference_warnings:
            LOG.warning("位置偏好降级: %s", warning)
        if (
            preference_fields.get("choose_seats")
            or preference_fields.get("seatDetailType") != "000"
            or preference_fields.get("is_jy") == "Y"
        ):
            LOG.info("本次订单软偏好: %s", preference_fields)

        # 5) 排队人数（train_date 在不同时期可能是纯日期或 JS 日期字符串，逐个尝试）
        self._book_stage = "getQueueCount"
        dto = form.get("queryLeftTicketRequestDTO") or {}
        q_data = {
            "train_date": date,
            "train_no": dto.get("train_no") or train.train_no,
            "stationTrainCode": dto.get("station_train_code") or train.code,
            "seatType": seat_code,
            "fromStationTelecode": dto.get("from_station") or train.from_telecode,
            "toStationTelecode": dto.get("to_station") or train.to_telecode,
            "leftTicket": left_ticket_str,
            "purpose_codes": "00",
            "train_location": train_location,
            "REPEAT_SUBMIT_TOKEN": token,
            "_json_att": "",
            "choose_Seats": "",
            "whatMinute": "",
        }
        date_candidates = [str(dto.get("train_date") or ""), date, _js_date_string(date)]
        j = {}
        for candidate in dict.fromkeys(x for x in date_candidates if x):
            q_data["train_date"] = candidate
            j = self._post_json(
                "/otn/confirmPassenger/getQueueCount",
                q_data,
                referer=BASE_12306 + "/otn/confirmPassenger/initDc",
            )
            if j.get("status"):
                break
        if not j.get("status"):
            raise RuntimeError(f"getQueueCount 失败: {j.get('messages') or j}")
        LOG.info("当前排队: %s", {k: (j.get("data") or {}).get(k) for k in ("countT", "count", "ticket")})

        # 6) 提交队列
        self._book_stage = "confirmSingleForQueue"
        confirm_data = {
            "passengerTicketStr": passenger_ticket_str,
            "oldPassengerStr": old_passenger_str,
            "randCode": "",
            "purpose_codes": "00",
            "key_check_isChange": key_check_isChange,
            "leftTicketStr": left_ticket_str,
            "train_location": train_location,
            "whatsSelect": "1",
            "roomType": "00",
            "dwAll": "N",
            "whatMinute": "",
            "REPEAT_SUBMIT_TOKEN": token,
            "_json_att": "",
            **preference_fields,
        }
        j = self._post_json(
            "/otn/confirmPassenger/confirmSingleForQueue",
            confirm_data,
            referer=BASE_12306 + "/otn/confirmPassenger/initDc",
        )
        if not j.get("status") or not (j.get("data") or {}).get("submitStatus"):
            raise RuntimeError(f"confirmSingleForQueue 失败: {(j.get('data') or {}).get('errMsg') or j.get('messages') or j}")
        LOG.info("确认提交成功，进入排队等待订单号…")

        # 7) 轮询订单号
        self._book_stage = "waitOrder"
        deadline = time.time() + wait_timeout
        order_id = None
        while time.time() < deadline:
            ms = int(time.time() * 1000)
            r = self.s.get(
                BASE_12306 + "/otn/confirmPassenger/queryOrderWaitTime",
                params={"random": str(ms), "tourFlag": "dc", "_": str(ms)},
                headers={"Referer": BASE_12306 + "/otn/confirmPassenger/initDc"},
                timeout=self.timeout,
            )
            try:
                j = r.json()
            except ValueError:
                time.sleep(2)
                continue
            data = j.get("data") or {}
            if data.get("orderId"):
                order_id = str(data["orderId"])
                break
            wait = data.get("waitTime")
            LOG.info("排队中… 预计等待 %s 秒，前方 %s 人", wait, data.get("queryOrderWaitTime") or data.get("waitCount") or "?")
            time.sleep(2)
        if not order_id:
            raise RuntimeError("等待订单号超时，请到 12306 订单页确认")
        LOG.info("订单号: %s", order_id)
        try:
            self._post_json(
                "/otn/confirmPassenger/resultOrderForDcQueue",
                {"orderId": order_id, "_json_att": "", "REPEAT_SUBMIT_TOKEN": token},
                referer=BASE_12306 + "/otn/confirmPassenger/initDc",
            )
        except Exception as exc:
            LOG.warning("resultOrderForDcQueue 调用失败（订单可能已生成）: %s", exc)
        self._book_stage = "done"
        return order_id


# ---------------------------------------------------------------------------
# 携程机票客户端（Selenium 抓包）
# ---------------------------------------------------------------------------
FLIGHT_INTERCEPT_JS = r"""
Object.defineProperty(navigator, 'webdriver', {get: () => undefined});
(function() {
  window.__flightResponses = window.__flightResponses || [];
  if (window.__flightHooked) { return; }
  window.__flightHooked = true;
  const origFetch = window.fetch;
  window.fetch = function() {
    var args = arguments;
    var url = typeof args[0] === 'string' ? args[0] : (args[0] && args[0].url) || '';
    return origFetch.apply(this, args).then(function(response) {
      if (url.indexOf('batchSearch') !== -1) {
        try {
          response.clone().text().then(function(body) {
            window.__flightResponses.push(body);
          }).catch(function() {});
        } catch (e) {}
      }
      return response;
    });
  };
  var origOpen = XMLHttpRequest.prototype.open;
  var origSend = XMLHttpRequest.prototype.send;
  XMLHttpRequest.prototype.open = function(method, url) {
    this._url = url;
    return origOpen.apply(this, arguments);
  };
  XMLHttpRequest.prototype.send = function() {
    var xhr = this;
    if (this._url && this._url.indexOf('batchSearch') !== -1) {
      xhr.addEventListener('load', function() {
        try { window.__flightResponses.push(xhr.responseText); } catch (e) {}
      });
    }
    return origSend.apply(this, arguments);
  };
})();
"""

CTRIP_CITY_CODES: dict[str, str] = {
    "北京": "bjs", "上海": "sha", "广州": "can", "深圳": "szx", "成都": "ctu",
    "重庆": "ckg", "杭州": "hgh", "南京": "nkg", "武汉": "wuh", "西安": "sia",
    "昆明": "kmg", "厦门": "xmn", "长沙": "csx", "青岛": "tao", "天津": "tsn",
    "郑州": "cgo", "三亚": "syx", "哈尔滨": "hrb", "沈阳": "she", "大连": "dlc",
    "济南": "tna", "福州": "foc", "南宁": "nng", "贵阳": "kwe", "兰州": "lhw",
    "银川": "inc", "太原": "tyn", "石家庄": "sjw", "合肥": "hfe", "南昌": "khh",
    "海口": "hak", "乌鲁木齐": "urc", "呼和浩特": "het", "长春": "cgq", "拉萨": "lxa",
    "西宁": "xnn", "宁波": "nbb", "温州": "wnz", "珠海": "zuh", "汕头": "swa",
    "桂林": "kwi", "丽江": "ljg", "西双版纳": "jhg", "香港": "hkg", "澳门": "mfm",
    "台北": "tpe",
}


def ctrip_city_code(name: str) -> str:
    name = (name or "").strip()
    if not name:
        raise ValueError("城市不能为空")
    if name in CTRIP_CITY_CODES:
        return CTRIP_CITY_CODES[name]
    low = name.lower()
    if re.fullmatch(r"[a-z]{3}", low):
        return low
    raise ValueError(f"未收录的携程城市代码: {name}，可直接填写 3 位城市码（如 bjs、sha）")


def parse_flight_responses(responses: Iterable[str], date: str) -> list[dict]:
    flights: dict[str, dict] = {}
    for body in responses:
        try:
            data = json.loads(body)
        except (TypeError, ValueError):
            continue
        itineraries = (data.get("data") or {}).get("flightItineraryList") or []
        for item in itineraries:
            try:
                f = _parse_itinerary(item, date)
            except Exception:
                f = None
            if f:
                flights[f["key"]] = f
    return sorted(flights.values(), key=lambda x: x["price"])


def _parse_itinerary(item: dict, date: str) -> dict | None:
    segments = item.get("flightSegments") or []
    if not segments:
        return None
    fl = segments[0].get("flightList") or []
    if not fl:
        return None
    first, last = fl[0], fl[-1]
    price_list = item.get("priceList") or []
    best: float | None = None
    for p in price_list:
        if p.get("cabin") not in (None, "Y"):
            continue
        ap = p.get("adultPrice") or 0
        if ap > 0 and (best is None or ap < best):
            best = ap
    if best is None:
        for p in price_list:
            ap = p.get("adultPrice") or 0
            if ap > 0 and (best is None or ap < best):
                best = ap
    if best is None:
        return None
    flight_nos = "→".join([f.get("flightNo", "") for f in fl if f.get("flightNo")])
    airlines: list[str] = []
    for f in fl:
        a = f.get("marketAirlineName") or ""
        if a and a not in airlines:
            airlines.append(a)
    dep = first.get("departureDateTime", "")
    arr = last.get("arrivalDateTime", "")
    return {
        "key": f"{flight_nos}|{dep}",
        "flight_no": flight_nos,
        "airline": "/".join(airlines),
        "from": first.get("departureAirportShortName") or "",
        "to": last.get("arrivalAirportShortName") or "",
        "dep_time": dep[11:16] if len(dep) >= 16 else dep,
        "arr_time": arr[11:16] if len(arr) >= 16 else arr,
        "departure": dep,
        "arrival": arr,
        "transfers": len(fl) - 1,
        "price": int(best),
        "date": date,
    }


# ---------------------------------------------------------------------------
# 空铁组合（路径 B：机票 + 火车票分开购买，脚本负责找最优组合）
# ---------------------------------------------------------------------------
def _train_datetimes(train: Train, fallback_date: str) -> tuple[datetime, datetime]:
    date_s = fallback_date
    if train.query_date:
        date_s = train.query_date
    elif train.start_date and len(train.start_date) == 8 and train.start_date.isdigit():
        date_s = f"{train.start_date[:4]}-{train.start_date[4:6]}-{train.start_date[6:8]}"
    start = datetime.strptime(f"{date_s} {train.start_time}", "%Y-%m-%d %H:%M")
    try:
        h, m = (int(x) for x in (train.duration or "00:00").split(":")[:2])
    except ValueError:
        h, m = 0, 0
    return start, start + timedelta(hours=h, minutes=m)


# 旧「套餐组合」的底层辅助函数：GUI 已统一使用 find_multi_leg_trips，这里保留用于兼容旧调用与单元测试。
def find_combined_trips(
    flights: list[dict],
    trains: list[Train],
    train_date: str,
    seats: list[str],
    ticket_type: str = "成人票",
    min_transfer: int = 150,
    max_transfer: int = 720,
    price_weight: float = 1.0,
    time_weight: float = 0.2,
    wait_weight: float = 0.1,
    flight_after: str = "",
    final_before: str = "",
    direct_only: bool = False,
    same_day_only: bool = False,
    limit: int = 100,
    meta: dict | None = None,
) -> list[dict]:
    """枚举「航班 + 火车」组合并按评分排序；返回最优的若干方案。

    评分 = 总价 × price_weight + 总耗时(分钟) × time_weight + 中转等待(分钟) × wait_weight。
    meta 会附加到每个结果上（例如出发/中转城市、城市码），便于打开对应购票页。
    """
    results: list[dict] = []
    for f in flights:
        price = f.get("price") or 0
        if price <= 0:
            continue
        if direct_only and int(f.get("transfers", 0)) > 0:
            continue
        try:
            dep = datetime.strptime(f.get("departure", ""), "%Y-%m-%d %H:%M:%S")
            arr = datetime.strptime(f.get("arrival", ""), "%Y-%m-%d %H:%M:%S")
        except ValueError:
            continue
        if flight_after and dep.strftime("%H:%M") < flight_after:
            continue
        for t in trains:
            try:
                t_start, t_end = _train_datetimes(t, train_date)
            except ValueError:
                continue
            if final_before and t_end.strftime("%H:%M") > final_before:
                continue
            wait = (t_start - arr).total_seconds() / 60.0
            if wait < min_transfer or wait > max_transfer:
                continue
            if same_day_only and t_start.date() != arr.date():
                continue
            for seat in seats:
                if not t.avail_ok(seat):
                    continue
                train_price = t.price_for(seat, ticket_type)
                if train_price is None:
                    continue
                total_min = (t_end - dep).total_seconds() / 60.0
                total_price = float(price) + train_price
                score = total_price * price_weight + total_min * time_weight + wait * wait_weight
                results.append(
                    {
                        "flight_no": f.get("flight_no", ""),
                        "airline": f.get("airline", ""),
                        "flight_from": f.get("from", ""),
                        "flight_to": f.get("to", ""),
                        "flight_dep": dep,
                        "flight_arr": arr,
                        "flight_price": int(price),
                        "transfers": f.get("transfers", 0),
                        "train_code": t.code,
                        "train_from": t.from_station,
                        "train_to": t.to_station,
                        "train_from_telecode": t.from_telecode,
                        "train_to_telecode": t.to_telecode,
                        "train_no": t.train_no,
                        "train_dep": t_start,
                        "train_arr": t_end,
                        "seat": seat,
                        "train_price": train_price,
                        "wait_min": round(wait, 1),
                        "total_price": round(total_price, 1),
                        "total_min": round(total_min, 1),
                        "score": round(score, 2),
                        "ticket_type": ticket_type,
                        "seat1": "",
                        "mode": "air_rail",
                        "meta": dict(meta or {}),
                    }
                )
    results.sort(key=lambda r: r["score"])
    return results[:limit]


def _leg_seat_price(train: Train, seats: list[str], ticket_type: str = "成人票"):
    for seat in seats:
        if train.avail_ok(seat):
            price = train.price_for(seat, ticket_type)
            if price is not None:
                return seat, price
    return None, None


def find_rail_combined_trips(
    first_trains: list[Train],
    second_trains: list[Train],
    seats: list[str],
    ticket_type: str = "成人票",
    min_transfer: int = 150,
    max_transfer: int = 720,
    price_weight: float = 1.0,
    time_weight: float = 0.2,
    wait_weight: float = 0.1,
    first_after: str = "",
    final_before: str = "",
    same_day_only: bool = False,
    high_speed_only: bool = False,
    limit: int = 1000,
    meta: dict | None = None,
) -> list[dict]:
    """铁铁组合：第一程火车/高铁 + 第二程火车/高铁，评分逻辑与空铁一致。"""
    results: list[dict] = []
    for t1 in first_trains:
        if high_speed_only and not train_kind_ok(t1.code, "高铁/动车"):
            continue
        try:
            dep1, arr1 = _train_datetimes(t1, t1.query_date or "")
        except ValueError:
            continue
        if first_after and dep1.strftime("%H:%M") < first_after:
            continue
        seat1, price1 = _leg_seat_price(t1, seats, ticket_type)
        if seat1 is None:
            continue
        for t2 in second_trains:
            if high_speed_only and not train_kind_ok(t2.code, "高铁/动车"):
                continue
            try:
                dep2, arr2 = _train_datetimes(t2, t2.query_date or "")
            except ValueError:
                continue
            if final_before and arr2.strftime("%H:%M") > final_before:
                continue
            wait = (dep2 - arr1).total_seconds() / 60.0
            if wait < min_transfer or wait > max_transfer:
                continue
            if same_day_only and dep2.date() != arr1.date():
                continue
            seat2, price2 = _leg_seat_price(t2, seats, ticket_type)
            if seat2 is None:
                continue
            total_price = float(price1) + float(price2)
            total_min = (arr2 - dep1).total_seconds() / 60.0
            score = total_price * price_weight + total_min * time_weight + wait * wait_weight
            results.append(
                {
                    "flight_no": t1.code,
                    "airline": "火车/高铁",
                    "flight_from": t1.from_station,
                    "flight_to": t1.to_station,
                    "flight_dep": dep1,
                    "flight_arr": arr1,
                    "flight_price": price1,
                    "transfers": 0,
                    "train_code": t2.code,
                    "train_from": t2.from_station,
                    "train_to": t2.to_station,
                    "train_from_telecode": t2.from_telecode,
                    "train_to_telecode": t2.to_telecode,
                    "train_no": t2.train_no,
                    "train_dep": dep2,
                    "train_arr": arr2,
                    "seat": seat2,
                    "train_price": price2,
                    "seat1": seat1,
                    "mode": "rail_rail",
                    "first_train_from": t1.from_station,
                    "first_train_to": t1.to_station,
                    "first_train_from_telecode": t1.from_telecode,
                    "first_train_to_telecode": t1.to_telecode,
                    "first_train_code": t1.code,
                    "first_train_date": t1.query_date or dep1.strftime("%Y-%m-%d"),
                    "wait_min": round(wait, 1),
                    "total_price": round(total_price, 1),
                    "total_min": round(total_min, 1),
                    "score": round(score, 2),
                    "ticket_type": ticket_type,
                    "meta": dict(meta or {}),
                }
            )
    results.sort(key=lambda r: r["score"])
    return results[:limit]


def build_flight_leg_options(
    flights: list[dict],
    from_code: str,
    to_code: str,
    date: str,
    direct_only: bool = False,
) -> list[dict]:
    """把携程航班结果转换为多段路线的统一 leg 结构。"""
    options: list[dict] = []
    for f in flights:
        price = f.get("price") or 0
        if price <= 0:
            continue
        if direct_only and int(f.get("transfers", 0) or 0) > 0:
            continue
        try:
            dep = datetime.strptime(f.get("departure", ""), "%Y-%m-%d %H:%M:%S")
            arr = datetime.strptime(f.get("arrival", ""), "%Y-%m-%d %H:%M:%S")
        except ValueError:
            continue
        options.append({
            "leg_type": "flight",
            "code": f.get("flight_no", ""),
            "from": f.get("from", ""),
            "to": f.get("to", ""),
            "dep": dep,
            "arr": arr,
            "price": float(price),
            "seat": "经济舱",
            "transfers": int(f.get("transfers", 0) or 0),
            "airline": f.get("airline", ""),
            "date": date,
            "from_code": from_code,
            "to_code": to_code,
        })
    options.sort(key=lambda item: (item["price"], item["dep"]))
    return options


def build_train_leg_options(
    trains: list[Train],
    seats: list[str],
    ticket_type: str = "成人票",
    high_speed_only: bool = False,
) -> list[dict]:
    """把 12306 车次转换为多段路线的统一 leg 结构（每程选择首个有票席别）。"""
    options: list[dict] = []
    for t in trains:
        if high_speed_only and not train_kind_ok(t.code, "高铁/动车"):
            continue
        try:
            dep, arr = _train_datetimes(t, t.query_date or "")
        except ValueError:
            continue
        seat, price = _leg_seat_price(t, seats, ticket_type)
        if seat is None:
            continue
        options.append({
            "leg_type": "train",
            "code": t.code,
            "from": t.from_station,
            "to": t.to_station,
            "dep": dep,
            "arr": arr,
            "price": float(price),
            "seat": seat,
            "transfers": 0,
            "airline": "",
            "date": dep.strftime("%Y-%m-%d"),
            "from_telecode": t.from_telecode,
            "to_telecode": t.to_telecode,
            "train_no": t.train_no,
        })
    options.sort(key=lambda item: (item["price"], item["dep"]))
    return options


def find_multi_leg_trips(
    legs_options: list[list[dict]],
    min_transfer: int = 150,
    max_transfer: int = 720,
    price_weight: float = 1.0,
    time_weight: float = 0.2,
    wait_weight: float = 0.1,
    first_after: str = "",
    final_before: str = "",
    same_day_only: bool = False,
    limit: int = 300,
    max_per_leg: int = 25,
    mode: str = "",
    meta: dict | None = None,
) -> list[dict]:
    """对 1~3 段（飞/铁任意组合）枚举可行方案并按统一评分排序。"""
    leg_count = len(legs_options)
    if leg_count < 1 or leg_count > 3:
        return []
    pruned: list[list[dict]] = []
    for idx, options in enumerate(legs_options):
        filtered: list[dict] = []
        for leg in options:
            if idx == 0 and first_after and leg["dep"].strftime("%H:%M") < first_after:
                continue
            if idx == leg_count - 1 and final_before and leg["arr"].strftime("%H:%M") > final_before:
                continue
            filtered.append(leg)
        if not filtered:
            return []
        filtered.sort(key=lambda item: (item["price"], item["dep"]))
        pruned.append(filtered[:max(1, int(max_per_leg))])

    results: list[dict] = []

    def walk(chain: list[dict], waits: list[float]) -> None:
        idx = len(chain)
        if idx == leg_count:
            first, last = chain[0], chain[-1]
            total_price = sum(float(leg["price"]) for leg in chain)
            total_min = (last["arr"] - first["dep"]).total_seconds() / 60.0
            wait_total = sum(waits)
            score = (
                total_price * price_weight
                + total_min * time_weight
                + wait_total * wait_weight
            )
            results.append({
                "mode": mode,
                "legs": chain,
                "leg_count": leg_count,
                "total_price": round(total_price, 1),
                "total_min": round(total_min, 1),
                "wait_min": round(wait_total, 1),
                "score": round(score, 2),
                "meta": dict(meta or {}),
            })
            return
        for leg in pruned[idx]:
            if idx == 0:
                walk([leg], [])
                continue
            prev = chain[-1]
            wait = (leg["dep"] - prev["arr"]).total_seconds() / 60.0
            if wait < min_transfer or wait > max_transfer:
                continue
            if same_day_only and leg["dep"].date() != prev["arr"].date():
                continue
            walk(chain + [leg], waits + [wait])

    walk([], [])
    results.sort(key=lambda item: item["score"])
    return results[:limit]


def _detect_browsers() -> list[str]:
    """返回本机已安装的浏览器（chrome / edge），避免对未安装的浏览器触发自动下载。"""
    found: list[str] = []
    chrome_paths = [
        os.path.join(os.environ.get("ProgramFiles", ""), "Google", "Chrome", "Application", "chrome.exe"),
        os.path.join(os.environ.get("ProgramFiles(x86)", ""), "Google", "Chrome", "Application", "chrome.exe"),
        os.path.join(os.environ.get("LOCALAPPDATA", ""), "Google", "Chrome", "Application", "chrome.exe"),
    ]
    edge_paths = [
        os.path.join(os.environ.get("ProgramFiles(x86)", ""), "Microsoft", "Edge", "Application", "msedge.exe"),
        os.path.join(os.environ.get("ProgramFiles", ""), "Microsoft", "Edge", "Application", "msedge.exe"),
    ]
    if shutil.which("chrome") or any(p and os.path.exists(p) for p in chrome_paths):
        found.append("chrome")
    if shutil.which("msedge") or any(p and os.path.exists(p) for p in edge_paths):
        found.append("edge")
    return found


class FlightClient:
    def __init__(self, headless: bool = True, browser: str = "auto"):
        self.headless = headless
        self.browser = (browser or "auto").lower()
        self.driver = None
        self._profile_dir = ""

    def _profiles_root(self) -> str:
        root = os.path.join(_BASE_DIR, "_selenium_cache", "profiles")
        os.makedirs(root, exist_ok=True)
        return root

    def _apply_options(self, opts, browser_name: str, profile_dir: str = "") -> None:
        if self.headless:
            opts.add_argument("--headless=new")
        opts.add_argument("--window-size=1920,1080")
        opts.add_argument("--disable-gpu")
        opts.add_argument("--no-sandbox")
        opts.add_argument("--disable-dev-shm-usage")
        opts.add_argument("--disable-blink-features=AutomationControlled")
        opts.add_argument("--lang=zh-CN")
        if profile_dir:
            # 显式指定用户数据目录，避免浏览器在系统 TEMP 下建目录失败
            opts.add_argument(f"--user-data-dir={profile_dir}")
        # 关键：无头模式的默认 UA 带 "HeadlessEdg/HeadlessChrome"，会被携程风控直接拦截；
        # 这里显式指定普通浏览器 UA。
        ua = (
            "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
            "(KHTML, like Gecko) Chrome/159.0.0.0 Safari/537.36"
            + (" Edg/159.0.0.0" if browser_name == "edge" else "")
        )
        opts.add_argument(f"--user-agent={ua}")
        opts.add_experimental_option("excludeSwitches", ["enable-automation"])
        opts.add_experimental_option("useAutomationExtension", False)

    def _ensure_driver(self) -> None:
        if self.driver is not None:
            return
        try:
            from selenium import webdriver
            from selenium.webdriver.chrome.options import Options as ChromeOptions
            from selenium.webdriver.edge.options import Options as EdgeOptions
        except ImportError as exc:
            raise RuntimeError(
                "查询机票需要 selenium，请先执行: pip install selenium（并确保本机已安装 Chrome 或 Edge）"
            ) from exc

        # 部分环境默认 TEMP 不可写，浏览器驱动解压扩展会报 cannot create temp dir；
        # 统一指到脚本目录下的临时目录。
        tmp_root = os.path.join(_BASE_DIR, "_selenium_cache", "tmp")
        os.makedirs(tmp_root, exist_ok=True)
        os.environ["TMP"] = tmp_root
        os.environ["TEMP"] = tmp_root

        if self.browser == "auto":
            order = _detect_browsers() or ["chrome", "edge"]
        else:
            order = [self.browser]
        errors: list[str] = []
        for name in order:
            if name not in ("chrome", "edge"):
                errors.append(f"{name}: 不支持的浏览器（可选 auto / chrome / edge）")
                continue
            for headless in ([True, False] if self.headless else [False]):
                previous = self.headless
                self.headless = headless
                profile_dir = ""
                try:
                    profile_dir = tempfile.mkdtemp(prefix=f"{name}_", dir=self._profiles_root())
                    if name == "chrome":
                        opts = ChromeOptions()
                        self._apply_options(opts, name, profile_dir)
                        driver = webdriver.Chrome(options=opts)
                    else:
                        opts = EdgeOptions()
                        self._apply_options(opts, name, profile_dir)
                        driver = webdriver.Edge(options=opts)
                except Exception as exc:  # 驱动/浏览器缺失等
                    errors.append(f"{name}(headless={headless}): {exc}")
                    if profile_dir:
                        shutil.rmtree(profile_dir, ignore_errors=True)
                    continue
                finally:
                    self.headless = previous
                self.driver = driver
                self._profile_dir = profile_dir
                self.driver.set_page_load_timeout(40)
                self.driver.execute_cdp_cmd(
                    "Page.addScriptToEvaluateOnNewDocument",
                    {"source": FLIGHT_INTERCEPT_JS},
                )
                LOG.info("浏览器已启动: %s（headless=%s）", name, headless)
                return
        raise RuntimeError(
            "无法启动 Chrome 或 Edge 浏览器；请安装 Chrome/Edge，或换用 --browser 指定。"
            " 详情: " + "；".join(errors[-4:])
        )

    def close(self) -> None:
        if self.driver is not None:
            try:
                self.driver.quit()
            except Exception:
                pass
            self.driver = None
        if self._profile_dir:
            shutil.rmtree(self._profile_dir, ignore_errors=True)
            self._profile_dir = ""

    def query(self, from_code: str, to_code: str, date: str) -> list[dict]:
        self._ensure_driver()
        from selenium.webdriver.support.ui import WebDriverWait
        from selenium.common.exceptions import TimeoutException

        url = (
            f"https://flights.ctrip.com/online/list/oneway-"
            f"{from_code.lower()}-{to_code.lower()}?depdate={date}"
        )
        got = False
        for attempt in range(1, 3):
            try:
                self.driver.get(url)
            except Exception as exc:
                LOG.warning("打开携程页面失败（第 %d 次）: %s", attempt, exc)
            try:
                WebDriverWait(self.driver, 25, 0.5).until(
                    lambda d: d.execute_script(
                        "return (window.__flightResponses && window.__flightResponses.length > 0) || false;"
                    )
                )
                got = True
                break
            except TimeoutException:
                LOG.warning("等待携程 batchSearch 响应超时（第 %d 次）", attempt)
        if not got:
            return []
        time.sleep(1.5)
        raw = self.driver.execute_script(
            "return JSON.stringify(window.__flightResponses || []);"
        )
        try:
            responses = json.loads(raw)
        except (TypeError, ValueError):
            responses = []
        flights = parse_flight_responses(responses, date)
        if not flights:
            LOG.warning("已收到携程响应但未解析到航班（页面结构可能已变化）")
        return flights


# ---------------------------------------------------------------------------
# 监控任务处理
# ---------------------------------------------------------------------------
def _task_name(task: dict, default: str) -> str:
    return str(task.get("name") or default)


def handle_train_task(
    task: dict, client: Train12306, notifier: Notifier, state: State,
    book_client: Train12306 | None = None, clock_offset: float = 0.0,
) -> bool:
    name = _task_name(task, f"火车票 {task.get('from')}→{task.get('to')} {task.get('date')}")
    date = str(task["date"])
    if task.get("auto_book") and state.is_uncertain(name):
        LOG.warning("[%s] 上次自动下单结果待核对，已暂停自动下单", name)
        return False
    if task.get("presale_wait"):
        try:
            try:
                advance = int(task.get("sale_advance") or 0)
            except Exception:
                advance = 0
            info = train_presale_info(
                date,
                sale_time=str(task.get("sale_time") or ""),
                advance_seconds=advance,
                offset_seconds=float(clock_offset or 0),
            )
        except Exception:
            info = {"on_sale": True, "sale_date": None, "sale_datetime": None}
        if not info["on_sale"]:
            sale_dt = info.get("sale_datetime")
            sale_text = sale_dt.strftime("%Y-%m-%d %H:%M") if sale_dt else str(info.get("sale_date") or date)
            seconds = max(0.0, float(info.get("seconds_until_ready") or 0))
            LOG.info(
                "[%s] 尚未开售，预计 %s 开售（还需 %.0f 分钟），继续等待",
                name, sale_text, seconds / 60.0,
            )
            return False
    auto_book = bool(task.get("auto_book"))
    if auto_book and state.is_booked(name):
        LOG.info("[%s] 已下单成功，跳过重复查询", name)
        return False
    from_code = client.station_code(str(task["from"]))
    to_code = client.station_code(str(task["to"]))
    seats = split_csv(task.get("seats")) or ["二等座"]
    train_filter = set(x.upper() for x in split_csv(task.get("trains")))
    after = str(task.get("depart_after") or "")
    before = str(task.get("depart_before") or "")
    allow_waitlist = bool(task.get("allow_waitlist", False))
    min_count = int(task.get("min_count", 1))
    ticket_type = str(task.get("ticket_type") or "成人票")
    purpose = TICKET_PURPOSE_CODES.get(ticket_type, "ADULT")
    train_kind = str(task.get("train_kind") or "全部")

    trains = client.query(date, from_code, to_code, purpose_codes=purpose)
    matched: list[tuple[Train, str, str]] = []
    for t in trains:
        if not train_kind_ok(t.code, train_kind):
            continue
        if train_filter and t.code.upper() not in train_filter:
            continue
        if after and t.start_time < after:
            continue
        if before and t.start_time > before:
            continue
        for seat in seats:
            raw = t.seats.get(seat, "")
            if availability_ok(raw, allow_waitlist, min_count):
                matched.append((t, seat, raw))
    if not matched:
        LOG.info("[%s] 暂无可购车票（共查询 %d 趟）", name, len(trains))
        return False

    matched.sort(key=lambda x: (x[0].start_time, x[0].code))
    bookable = [item for item in matched if not is_waitlist_status(item[2])]
    if auto_book and not bookable:
        LOG.info(
            "[%s] 当前仅有候补席别，不执行普通自动下单；会发送候补提醒，"
            "如需候补请到 12306 官方页面提交", name,
        )
    if auto_book and bookable:
        booking_passengers = task.get("passengers") if isinstance(task.get("passengers"), list) else None
        booking_preferences = {
            "seat_positions": task.get("seat_positions") or [],
            "berth": task.get("berth_pref") or {},
            "quiet_carriage": bool(task.get("quiet_carriage")),
        }
        if book_client is None:
            LOG.warning(
                "[%s] 已命中但未登录 12306，跳过自动下单（请在「下单」页扫码登录）", name
            )
        else:
            try:
                max_attempts = int(task.get("book_max_attempts", 5) or 5)
            except Exception:
                max_attempts = 5
            max_attempts = max(1, min(10, max_attempts))
            # 只有明确未进入排队确认阶段的失败才换下一个候选，避免重复订单。
            safe_retry_stages = {
                "submitOrderRequest", "initDc", "passengers", "checkOrderInfo", "getQueueCount",
            }
            candidates = bookable[:max_attempts]
            for attempt, (t, seat, raw) in enumerate(candidates, start=1):
                try:
                    book_client._book_stage = ""
                except Exception:
                    pass
                try:
                    order_id = book_client.book(
                        date, t, seat,
                        passenger_name=str(task.get("passenger_name") or ""),
                        passenger_id=str(task.get("passenger_id") or ""),
                        purpose_codes=purpose,
                        passengers=booking_passengers,
                        preferences=booking_preferences,
                    )
                except Exception as exc:
                    stage = getattr(book_client, "_book_stage", "")
                    LOG.error(
                        "[%s] 自动下单失败（候选 %d/%d：%s %s，阶段 %s）: %s",
                        name, attempt, len(candidates), t.code, seat, stage or "?", exc,
                    )
                    if stage not in safe_retry_stages:
                        if stage in ("confirmSingleForQueue", "waitOrder"):
                            detail = f"{t.code} {seat} 阶段 {stage}: {exc}"
                            try:
                                state.mark_uncertain(name, detail)
                            except Exception as state_exc:
                                LOG.error("记录订单待核对状态失败: %s", state_exc)
                            notifier.send(
                                f"【订单待核对】{name}",
                                f"{detail}\n\n"
                                "12306 可能已经生成订单，为避免重复下单已停止该任务的自动下单。\n"
                                "请登录 12306 订单页核对；确认没有订单后，重新开始监控并按提示清除待核对标记。",
                            )
                            return True
                        break
                    continue
                state.mark_booked(name, order_id)
                notifier.send(
                    f"【监控下单成功】{name}",
                    f"{t.code} {seat} 订单号: {order_id}\n"
                    "请在 30 分钟内到 12306 完成支付；未支付订单会自动取消。\n"
                    "也可在界面「下单」页点击「③ 待支付订单」打开订单页。",
                )
                return True
    sig = ";".join(f"{t.code}:{seat}" for t, seat, _ in matched[:30])
    if state.seen(name, sig):
        LOG.info("[%s] 车票仍可购买，但该组合已通知过", name)
        return False
    lines = []
    for t, seat, raw in matched[:20]:
        price = t.price_for(seat, ticket_type)
        price_text = f"  约¥{price:g}" if price is not None else ""
        lines.append(
            f"{t.code}  {t.from_station} {t.start_time} → {t.to_station} {t.arrive_time}"
            f"  历时 {t.duration}  |  {seat}: {raw}{price_text}  |  canWebBuy={t.can_web_buy}"
        )
    notifier.send(f"【火车票有票】{name}", "\n".join(lines))
    state.mark(name, sig)
    if task.get("auto_open"):
        first = matched[0][0]
        try:
            webbrowser.open(client.booking_url(first, date, matched[0][1]))
        except Exception as exc:
            LOG.warning("打开 12306 购票页失败: %s", exc)
    return True


def handle_flight_task(task: dict, notifier: Notifier, state: State, client: FlightClient) -> bool:
    name = _task_name(task, f"机票 {task.get('from')}→{task.get('to')} {task.get('date')}")
    date = str(task["date"])
    from_code = ctrip_city_code(str(task["from"]))
    to_code = ctrip_city_code(str(task["to"]))
    flights = client.query(from_code, to_code, date)
    if not flights:
        LOG.warning("[%s] 未获取到航班数据", name)
        return False
    if task.get("direct_only"):
        flights = [f for f in flights if int(f.get("transfers", 0)) == 0]
        if not flights:
            LOG.warning("[%s] 未获取到直飞航班", name)
            return False
    after = str(task.get("depart_after") or "")
    before = str(task.get("depart_before") or "")
    if after or before:
        flights = [
            f for f in flights
            if (not after or str(f.get("dep_time", "")) >= after)
            and (not before or str(f.get("dep_time", "")) <= before)
        ]
        if not flights:
            LOG.warning("[%s] 未获取到指定时间范围内的航班", name)
            return False
    flights.sort(key=lambda x: x["price"])
    cheapest = flights[0]
    target = int(task.get("target_price") or 0)
    drop_percent = float(task.get("drop_percent") or 0)
    prev_low = state.get_price(name)

    trigger = bool(target and cheapest["price"] <= target)
    if drop_percent and prev_low and cheapest["price"] <= prev_low * (1 - drop_percent / 100.0):
        trigger = True
    if prev_low is None or cheapest["price"] < prev_low:
        state.set_price(name, cheapest["price"])

    LOG.info("[%s] 最低价 %s 元 %s（上次最低 %s）", name, cheapest["price"], cheapest["flight_no"], prev_low)
    if not trigger:
        return False
    sig = f"{cheapest['key']}|{cheapest['price']}"
    if state.seen(name, sig):
        LOG.info("[%s] 达到条件但该报价已通知过", name)
        return False
    top5 = format_flight_table(flights, limit=5)
    notifier.send(
        f"【机票低价】{name}",
        f"最低 {cheapest['price']} 元（目标 {target or '—'}）\n{top5}\n"
        f"购票页: https://flights.ctrip.com/online/list/oneway-{from_code}-{to_code}?depdate={date}",
    )
    state.mark(name, sig)
    return True


# ---------------------------------------------------------------------------
# 子命令
# ---------------------------------------------------------------------------
def cmd_train(args: argparse.Namespace) -> int:
    client = Train12306()
    date = args.date
    from_code = client.station_code(args.from_station)
    to_code = client.station_code(args.to_station)
    seats = split_csv(args.seats) or ["二等座"]
    train_filter = set(x.upper() for x in split_csv(args.trains))
    train_kind = getattr(args, "train_kind", "全部")
    purpose = TICKET_PURPOSE_CODES.get(getattr(args, "ticket_type", "成人票"), "ADULT")
    trains = client.query(date, from_code, to_code, purpose_codes=purpose)
    filtered = []
    for t in trains:
        if not train_kind_ok(t.code, train_kind):
            continue
        if train_filter and t.code.upper() not in train_filter:
            continue
        if args.after and t.start_time < args.after:
            continue
        if args.before and t.start_time > args.before:
            continue
        filtered.append(t)
    if args.json:
        print(json.dumps([asdict(t) for t in filtered], ensure_ascii=False, indent=2))
    else:
        print(f"共查询到 {len(filtered)} 趟（{args.from_station} → {args.to_station}，{date}）")
        if filtered:
            print(format_train_table(filtered, seats))
    return 0


def cmd_flight(args: argparse.Namespace) -> int:
    from_code = ctrip_city_code(args.from_city)
    to_code = ctrip_city_code(args.to_city)
    client = FlightClient(headless=not args.no_headless, browser=args.browser)
    try:
        flights = client.query(from_code, to_code, args.date)
    finally:
        client.close()
    after = getattr(args, "after", "")
    before = getattr(args, "before", "")
    if after or before:
        flights = [
            f for f in flights
            if (not after or str(f.get("dep_time", "")) >= after)
            and (not before or str(f.get("dep_time", "")) <= before)
        ]
    if args.json:
        print(json.dumps(flights, ensure_ascii=False, indent=2))
        return 0
    if not flights:
        print("未获取到航班数据（可能是反爬、无航线或页面结构已变）")
        return 1
    flights.sort(key=lambda x: x["price"])
    print(f"共获取 {len(flights)} 个航班报价，按价格从低到高：")
    print(format_flight_table(flights, limit=25))
    if args.target and flights[0]["price"] <= args.target:
        print(f"\n>>> 最低价 {flights[0]['price']} 元已达到目标价 {args.target} 元")
    return 0


def cmd_watch(args: argparse.Namespace) -> int:
    cfg = load_json(args.config)
    tasks = cfg.get("tasks") or []
    if not tasks:
        raise SystemExit("配置文件里没有 tasks")
    notifier = Notifier(cfg.get("notify"))
    state = State(cfg.get("state_file", "tickethunter_state.json"))
    train_client = Train12306(cfg.get("user_agent"))
    cli_train_client = QueryCacheClient(train_client, ttl=0.35)
    flight_client: FlightClient | None = None
    clock_offset = 0.0
    has_presale = any(
        t.get("type") == "train" and t.get("presale_wait") and t.get("enabled", True)
        for t in tasks
    )
    if has_presale:
        try:
            clock_info = train_client.sync_clock(samples=3, timeout=8)
            clock_offset = float(clock_info.get("offset", 0.0))
            LOG.info(
                "12306 服务器校时完成：偏差 %+.2f 秒（RTT %.0f ms）",
                clock_offset, float(clock_info.get("rtt", 0.0)) * 1000,
            )
        except Exception as exc:
            LOG.warning("12306 服务器校时失败，使用本机时间: %s", exc)

    # 自动下单使用独立会话，避免与监控查询共用同一个 requests.Session。
    auto_book_tasks = [
        t for t in tasks
        if t.get("type") == "train" and t.get("auto_book") and t.get("enabled", True)
    ]
    book_client: Train12306 | None = None
    book_logged_in = False
    if getattr(args, "login", "none") != "none" or getattr(args, "cookie", "") or auto_book_tasks:
        book_client = Train12306(cfg.get("user_agent"))
        cookie_path = getattr(args, "cookie", "")
        if cookie_path:
            try:
                book_client.load_cookies(cookie_path)
                LOG.info("自动下单会话已载入 cookie: %s", cookie_path)
            except Exception as exc:
                LOG.error("载入自动下单 cookie 失败: %s", exc)
        if not book_client.is_logged_in() and getattr(args, "login", "none") == "qr":
            try:
                LOG.info("自动下单需要登录 12306，开始扫码…")
                book_client.login_by_qr(qr_path=Path(cfg.get("qr_file") or "12306_qr.png"))
            except Exception as exc:
                LOG.error("启动时扫码登录失败: %s", exc)
        book_logged_in = book_client.is_logged_in()
        if auto_book_tasks:
            if book_logged_in:
                LOG.info("12306 已登录，自动下单可用")
            else:
                LOG.warning(
                    "有 auto_book 任务但未登录 12306；将只提醒，不自动下单。"
                    "请加 --login qr 或 --cookie 启动"
                )

    login_state: dict = {"lost": False, "thread": None, "last_attempt": 0.0}
    qr_path = Path(cfg.get("qr_file") or "12306_qr.png")

    def begin_login_recovery() -> None:
        nonlocal book_logged_in
        if book_client is None:
            return
        thread = login_state.get("thread")
        if thread is not None and thread.is_alive():
            return
        login_state["last_attempt"] = time.time()
        LOG.warning(
            "自动下单登录已失效，自动下单任务暂停；正在生成 12306 二维码: %s",
            qr_path.resolve(),
        )

        def worker() -> None:
            nonlocal book_logged_in
            try:
                book_client.login_by_qr(qr_path=qr_path, timeout=180)
                if book_client.is_logged_in():
                    book_logged_in = True
                    login_state["lost"] = False
                    LOG.info("登录已恢复，自动下单任务继续")
                else:
                    LOG.warning("扫码流程结束，但登录态仍未确认，自动下单继续暂停")
            except Exception as exc:
                LOG.error("登录自动恢复失败: %s", exc)

        recovery_thread = threading.Thread(target=worker, daemon=True)
        login_state["thread"] = recovery_thread
        recovery_thread.start()

    def check_login_before_sale(label: str) -> None:
        nonlocal book_logged_in
        if book_client is None or not book_logged_in:
            return
        try:
            valid = book_client.is_logged_in()
        except Exception as exc:
            LOG.warning("开售前 %s 登录复查失败（网络/接口错误）: %s", label, exc)
            return
        if valid:
            LOG.info("开售前 %s 登录复查通过", label)
            return
        book_logged_in = False
        login_state["lost"] = True
        LOG.warning(
            "开售前 %s 登录复查：登录已失效，自动下单任务暂停；请扫描二维码恢复",
            label,
        )
        begin_login_recovery()

    def run_one(task: dict) -> None:
        nonlocal flight_client, clock_offset
        ttype = task.get("type", "train")
        try:
            if ttype == "train":
                handle_train_task(
                    task, cli_train_client, notifier, state,
                    book_client=book_client if book_logged_in else None,
                    clock_offset=clock_offset,
                )
                clock_offset = float(getattr(train_client, "clock_offset", clock_offset))
            elif ttype == "flight":
                if flight_client is None:
                    flight_client = FlightClient(
                        headless=bool(task.get("headless", True)),
                        browser=str(task.get("browser", "auto")),
                    )
                handle_flight_task(task, notifier, state, flight_client)
            else:
                LOG.warning("未知任务类型: %s", ttype)
        except Exception as exc:
            LOG.error("任务执行失败 [%s]: %s", task.get("name", ttype), exc)

    LOG.info("已加载 %d 个监控任务，Ctrl+C 停止", len(tasks))
    next_run: dict[int, float] = {}
    waiting_logged: set[str] = set()
    login_checked_3m: set[str] = set()
    login_checked_1m: set[str] = set()
    final_synced: set[str] = set()
    try:
        while True:
            if getattr(args, "once", False):
                for task in tasks:
                    if task.get("enabled", True):
                        run_one(task)
                break
            now = time.time()
            for i, task in enumerate(tasks):
                if not task.get("enabled", True):
                    continue
                if now < next_run.get(i, 0):
                    continue
                task_name = str(task.get("name", ""))
                ttype = task.get("type", "train")
                base_interval = max(2, int(task.get("interval", 5)))
                if ttype == "train":
                    clock_offset = float(getattr(train_client, "clock_offset", clock_offset))
                if ttype == "train" and task.get("auto_book") and state.is_uncertain(task_name):
                    LOG.warning(
                        "[%s] 订单待核对，自动下单任务暂停；请先核对 12306 后重新运行",
                        task_name,
                    )
                    next_run[i] = now + 3600
                    continue
                if ttype == "train" and task.get("auto_book") and login_state["lost"]:
                    if book_logged_in:
                        login_state["lost"] = False
                    else:
                        LOG.warning("[%s] 登录失效，等待扫码后恢复自动下单", task_name)
                        recovery = login_state.get("thread")
                        if (
                            (recovery is None or not recovery.is_alive())
                            and time.time() - login_state["last_attempt"] > 60
                        ):
                            begin_login_recovery()
                        next_run[i] = now + 2.0
                        continue

                plan = None
                if ttype == "train" and task.get("presale_wait"):
                    try:
                        try:
                            advance = int(task.get("sale_advance") or 0)
                        except Exception:
                            advance = 0
                        plan = train_presale_plan(
                            str(task.get("date", "")),
                            sale_time=str(task.get("sale_time") or ""),
                            advance_seconds=advance,
                            offset_seconds=clock_offset,
                            base_interval=base_interval,
                            sale_burst=bool(task.get("sale_burst", True)),
                        )
                    except Exception as exc:
                        LOG.warning("[%s] 预售排程计算失败: %s", task_name, exc)
                        plan = None
                    if plan is not None and not plan["query"]:
                        sale_dt = plan.get("sale_datetime")
                        sale_text = (
                            sale_dt.strftime("%Y-%m-%d %H:%M")
                            if sale_dt else str(plan.get("sale_date") or task.get("date"))
                        )
                        remaining = max(0.0, float(plan.get("seconds_until_ready") or 0))
                        if task_name not in waiting_logged:
                            waiting_logged.add(task_name)
                            LOG.info(
                                "[%s] 尚未开售，预计 %s 开售（还需 %.0f 分钟），等待中",
                                task_name, sale_text, remaining / 60.0,
                            )
                        # 与 GUI 一致：开售前 3 分钟 / 1 分钟复查登录，1 分钟做最终校时。
                        if task.get("auto_book") and book_logged_in:
                            if remaining <= 180 and task_name not in login_checked_3m:
                                login_checked_3m.add(task_name)
                                if remaining > 60 or task_name in login_checked_1m:
                                    check_login_before_sale("3 分钟")
                            if remaining <= 60 and task_name not in login_checked_1m:
                                login_checked_1m.add(task_name)
                                check_login_before_sale("1 分钟")
                        if remaining <= 60 and task_name not in final_synced:
                            final_synced.add(task_name)
                            try:
                                clock_info = train_client.sync_clock(samples=3, timeout=6)
                                clock_offset = float(clock_info.get("offset", 0.0))
                                LOG.info(
                                    "开售前最终校时完成：偏差 %+.2f 秒（RTT %.0f ms）",
                                    clock_offset,
                                    float(clock_info.get("rtt", 0.0)) * 1000,
                                )
                            except Exception as exc:
                                LOG.warning("开售前最终校时失败: %s", exc)
                        next_run[i] = time.time() + max(0.2, presale_wait_delay(remaining))
                        continue

                if plan is not None:
                    waiting_logged.discard(task_name)
                    delay = max(0.0, float(plan["next_delay"]))
                    jitter = 0.0
                    if plan["phase"] == "burst":
                        jitter = random.uniform(0.0, 0.05)
                    elif plan["phase"] == "normal":
                        jitter = random.uniform(0, min(2, base_interval * 0.05))
                    next_run[i] = now + delay + jitter
                else:
                    next_run[i] = now + base_interval + random.uniform(
                        0, min(2, base_interval * 0.05)
                    )
                run_one(task)
            due_times = [
                next_run.get(idx, 0)
                for idx, task in enumerate(tasks)
                if task.get("enabled", True)
            ]
            wait_seconds = (
                min(1.0, max(0.05, min(due_times) - time.time()))
                if due_times else 1.0
            )
            time.sleep(wait_seconds)
    except KeyboardInterrupt:
        LOG.info("已停止监控")
    finally:
        if flight_client is not None:
            flight_client.close()
    return 0


def cmd_book(args: argparse.Namespace) -> int:
    client = Train12306()
    date = args.date
    from_code = client.station_code(args.from_station)
    to_code = client.station_code(args.to_station)
    ticket_type = getattr(args, "ticket_type", "成人票") or "成人票"
    purpose = TICKET_PURPOSE_CODES.get(ticket_type, "ADULT")
    trains = client.query(date, from_code, to_code, purpose_codes=purpose)
    target = next((t for t in trains if t.code.upper() == args.train.upper()), None)
    if not target:
        raise SystemExit(f"未找到车次 {args.train}")
    raw = target.seats.get(args.seat, "")
    print(f"命中车次: {target.code} {target.from_station} {target.start_time} -> "
          f"{target.to_station} {target.arrive_time}，{args.seat}={raw or '无'}")
    if not availability_ok(raw, allow_waitlist=True):
        print("提示：当前该席别无票，仍可尝试提交（可能进入候补或失败）")

    if args.cookie:
        client.load_cookies(args.cookie)
    if not client.is_logged_in():
        if args.login == "qr":
            client.login_by_qr()
        else:
            raise SystemExit(
                "当前未登录。请使用 --login qr 扫码登录，或先用 --cookie 指定从浏览器导出的 cookie 文件。"
            )
    if not args.yes:
        answer = input("确认尝试提交订单？输入 yes 继续: ").strip().lower()
        if answer != "yes":
            print("已取消")
            return 1
    order_id = client.book(
        date,
        target,
        args.seat,
        passenger_name=args.passenger,
        passenger_id=args.id_no,
        purpose_codes=purpose,
    )
    print(f"\n下单成功，订单号: {order_id}")
    print("请在 30 分钟内打开 12306 App / 官网完成支付，否则订单会自动取消。")
    return 0


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------
def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="tickethunter",
        description="12306 火车票 + 携程机票 统一监控/抢票脚本",
    )
    parser.add_argument("--debug", action="store_true", help="输出调试日志")
    sub = parser.add_subparsers(dest="command", required=True)

    p_train = sub.add_parser("train", help="查询 12306 余票")
    p_train.add_argument("--date", required=True, help="出发日期 YYYY-MM-DD")
    p_train.add_argument("--from", dest="from_station", required=True, help="出发站，如 北京 / 北京南 / BJP")
    p_train.add_argument("--to", dest="to_station", required=True, help="到达站")
    p_train.add_argument("--seats", default="二等座,一等座", help="逗号分隔的席别")
    p_train.add_argument("--trains", default="", help="只显示这些车次，逗号分隔，如 G1,G3")
    p_train.add_argument("--after", default="", help="只看该时间之后发车的，如 07:00")
    p_train.add_argument("--before", default="", help="只看该时间之前发车的，如 20:00")
    p_train.add_argument("--ticket-type", choices=TRAIN_TICKET_TYPES, default="成人票",
                         help="票种：成人票/学生票/儿童票（学生票需已核验学生优惠资质）")
    p_train.add_argument("--train-kind", choices=TRAIN_KIND_VALUES, default="全部",
                         help="车次类型：全部/高铁动车/普通列车（高铁票即 G/D/C 车次）")
    p_train.add_argument("--json", action="store_true")
    p_train.set_defaults(func=cmd_train)

    p_flight = sub.add_parser("flight", help="查询携程机票价格（需要 selenium）")
    p_flight.add_argument("--date", required=True)
    p_flight.add_argument("--from", dest="from_city", required=True)
    p_flight.add_argument("--to", dest="to_city", required=True)
    p_flight.add_argument("--target", type=int, default=0, help="目标价，低于等于该价时提示")
    p_flight.add_argument("--no-headless", action="store_true", help="显示浏览器窗口（便于人工验证码）")
    p_flight.add_argument("--browser", choices=["auto", "chrome", "edge"], default="auto", help="使用哪个浏览器")
    p_flight.add_argument("--after", default="", help="只看该时间之后起飞的，如 07:00")
    p_flight.add_argument("--before", default="", help="只看该时间之前起飞的，如 20:00")
    p_flight.add_argument("--json", action="store_true")
    p_flight.set_defaults(func=cmd_flight)

    p_watch = sub.add_parser("watch", help="按配置文件循环监控火车票 + 机票")
    p_watch.add_argument("--config", required=True)
    p_watch.add_argument("--once", action="store_true", help="只检查一轮后退出")
    p_watch.add_argument("--login", choices=["qr", "cookie", "none"], default="none",
                         help="启动时登录 12306，供命中自动下单使用；cookie 需同时给 --cookie")
    p_watch.add_argument("--cookie", default="", help="浏览器导出的 cookie JSON 文件")
    p_watch.set_defaults(func=cmd_watch)

    p_book = sub.add_parser("book", help="尝试自动提交 12306 订单（实验性）")
    p_book.add_argument("--date", required=True)
    p_book.add_argument("--from", dest="from_station", required=True)
    p_book.add_argument("--to", dest="to_station", required=True)
    p_book.add_argument("--train", required=True, help="车次，如 G1")
    p_book.add_argument("--seat", default="二等座")
    p_book.add_argument("--ticket-type", choices=TRAIN_TICKET_TYPES, default="成人票",
                        help="票种：成人票/学生票/儿童票（学生票需乘车人为学生且已核验资质）")
    p_book.add_argument("--passenger", default="", help="常用联系人姓名，不填取第一个")
    p_book.add_argument("--id-no", dest="id_no", default="", help="常用联系人证件号")
    p_book.add_argument("--login", choices=["qr", "cookie", "none"], default="none")
    p_book.add_argument("--cookie", default="", help="浏览器导出的 cookie JSON 文件")
    p_book.add_argument("--yes", action="store_true", help="跳过确认直接提交")
    p_book.set_defaults(func=cmd_book)
    return parser


def main(argv: list[str] | None = None) -> int:
    _reconfigure_stdout()
    parser = build_parser()
    args = parser.parse_args(argv)
    logging.basicConfig(
        level=logging.DEBUG if args.debug else logging.INFO,
        format="%(asctime)s %(levelname)s %(message)s",
        datefmt="%H:%M:%S",
    )
    try:
        return int(args.func(args))
    except KeyboardInterrupt:
        print("\n已中断")
        return 130
    except Exception as exc:
        LOG.error("%s", exc)
        if args.debug:
            raise
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
