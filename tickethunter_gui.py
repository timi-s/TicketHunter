#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
TicketHunter 图形界面

直接双击同目录下的「启动界面.bat」，或运行：
    python tickethunter_gui.py

包含六个页面：
    火车/高铁 12306 余票查询（支持票种、显示票价、可双击车次打开购票页、可加入监控）
    机票     携程航班价格查询（可按目标价监控）
    多段路线 1~3 段飞/铁任意组合的路线搜索与评分（含原套餐组合的空铁/铁铁、多中转候选、权重与排序）
    监控     火车票 + 机票 任务的循环监控，命中后弹窗 + 声音 + 已配置的推送渠道
    下单     12306 扫码/cookie 登录 + 自动提交订单（实验性）
    设置     配置钉钉 / 企业微信 / Server酱 / 邮件 / Webhook 通知
"""
from __future__ import annotations

import calendar
import json
import logging
import os
import queue
import random
import sys
import threading
import time
import traceback
import webbrowser
from datetime import date as date_cls, datetime, timedelta
from pathlib import Path
from urllib.parse import quote

import tkinter as tk
from tkinter import filedialog, messagebox, ttk

if getattr(sys, "frozen", False):
    # 打包后的 EXE：可写数据（config/state/二维码）放在 EXE 同目录，只读资源在 _MEIPASS
    BASE_DIR = Path(sys.executable).resolve().parent
    RESOURCE_DIR = Path(getattr(sys, "_MEIPASS", BASE_DIR))
else:
    BASE_DIR = Path(__file__).resolve().parent
    RESOURCE_DIR = BASE_DIR
for _path in (BASE_DIR, RESOURCE_DIR):
    if str(_path) not in sys.path:
        sys.path.insert(0, str(_path))

import tickethunter as th  # noqa: E402
from tickethunter_theme import (
    ACCENT, ACCENT_DARK, BG, BORDER, CARD, HEADER_BG, MUTED, TEXT,
)
from tickethunter_widgets import (
    CalendarPanel, GuiLogHandler, GuiNotifier, TimePanel,
    _bind_flat_hover, _gradient_rgb, _mix,
)

CONFIG_PATH = BASE_DIR / "config.json"
EXAMPLE_CONFIG_PATH = RESOURCE_DIR / "config.example.json"
STATIONS_FILE = RESOURCE_DIR / "stations.json"
PAYMENT_URL = "https://kyfw.12306.cn/otn/queryOrder/initNoComplete"

TRAIN_SEATS = [
    "二等座", "一等座", "商务座", "硬卧", "软卧", "硬座", "无座",
    "特等座", "高级软卧", "动卧", "软座",
]
TRAIN_SEATS_MORE = ("硬座", "无座", "特等座", "高级软卧", "动卧", "软座")
TRAIN_SEATS_COMMON = tuple(name for name in TRAIN_SEATS if name not in TRAIN_SEATS_MORE)

# 界面配色

COMBO_STRATEGIES = ("均衡", "价格优先", "时间优先", "稳妥优先", "自定义")
COMBO_PRESETS = {
    "均衡": (1.0, 0.2, 0.1),
    "价格优先": (2.0, 0.05, 0.02),
    "时间优先": (0.3, 0.6, 0.3),
    "稳妥优先": (0.8, 0.15, 0.5),
}
ROUTE_STRATEGIES = COMBO_STRATEGIES
TRAIN_INTERVAL_CHOICES = ("2", "3", "5", "10", "15", "25", "30", "60", "120", "300")
FLIGHT_INTERVAL_CHOICES = ("60", "120", "300", "600", "900")
ROUTE_HINT = (
    "飞=飞机，铁=火车/高铁；支持 1~3 段共 14 种组合（空铁/铁铁即两段的飞铁/铁铁）。"
    "中转地可填多个候选（逗号分隔，逐个查询）；国际航班可填 3 位城市码（如 tyo、sin）；"
    "火车段仅支持中国铁路。点击表头排序，双击方案打开购票页。"
)


def default_config() -> dict:
    return {
        "user_agent": "",
        "state_file": "tickethunter_state.json",
        "notify": {"console": True},
        "tasks": [],
    }


class TicketHunterApp(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("TicketHunter 抢票助手 · 12306 火车票/高铁票 / 机票 / 多段路线")
        screen_w, screen_h = self.winfo_screenwidth(), self.winfo_screenheight()
        win_w = min(1200, max(960, screen_w - 80))
        win_h = min(800, max(620, screen_h - 110))
        self.geometry(f"{win_w}x{win_h}+{max(0, (screen_w - win_w) // 2)}+{max(0, (screen_h - win_h) // 2)}")
        self.minsize(min(960, win_w), min(620, win_h))
        self.configure(bg=BG)
        self._closing = False
        self.ui_queue: "queue.Queue[tuple]" = queue.Queue()

        self.config_data = self._load_config()
        self.train_results = []
        self.flight_results = []
        self.train_rows: dict[str, dict] = {}
        self.task_rows: dict[str, int] = {}
        self.monitor_thread: threading.Thread | None = None
        self.monitor_stop = threading.Event()
        self._monitor_enabled: dict[str, bool] = {}
        self.book_thread: threading.Thread | None = None
        self.passenger_thread: threading.Thread | None = None
        self._passenger_list: list[dict] = []
        self._selected_passengers: list[dict] = []
        self._seat_positions: list[str] = []
        self._berth_pref = {"lower": 0, "middle": 0, "upper": 0}
        self._quiet_carriage = False
        self._suppress_manual_passenger_edit = False
        self._passenger_dialog: tk.Toplevel | None = None
        self.book_client: th.Train12306 | None = None
        self.book_logged_in = False
        self._login_lost = False
        self._pending_order_id = ""
        self._pending_order_deadline = 0.0
        self._pending_countdown_job = None
        self._pending_reminded: set[int] = set()
        self.qr_image = None
        self.flight_query_thread = None
        self.train_query_thread = None
        self.smart_thread: threading.Thread | None = None
        self.route_results: list[dict] = []
        self.route_rows: dict[str, dict] = {}
        self.route_context: dict = {}
        self.route_best: dict | None = None
        self.route_query_thread: threading.Thread | None = None
        self.route_wait_thread: threading.Thread | None = None
        self.route_wait_stop = threading.Event()
        self.route_wait_token = 0
        self.route_sort_col: str | None = "score"
        self.route_sort_rev = False
        self.task_status: dict[str, str] = {}
        self.train_view = None
        self.flight_view = None
        self.plan_query_thread: threading.Thread | None = None
        self.plan_rows: dict[str, dict] = {}
        self.plan_reference = False
        self.plan_sale_time = ""
        self.plan_query = {}
        self.train_sort_col = None
        self.train_sort_rev = False
        self.flight_sort_col = None
        self.flight_sort_rev = False
        self._toasts: list = []
        self._activity_count = 0
        self._accent_phase = 0.0
        self._pulse_phase = False
        self._pulse_active = False
        self._status_color = "#64748b"
        self._palette_win = None
        self._palette_entry = None
        self._calendar_popup: CalendarPanel | None = None
        self._time_panel: TimePanel | None = None
        try:
            self.attributes("-alpha", 0.0)
        except Exception:
            pass

        self._setup_style()
        self._build_ui()
        self._load_settings_into_ui()
        self._load_ui_state_into_ui()
        self.refresh_tasks()

        try:
            icon_path = RESOURCE_DIR / "icon.png"
            if icon_path.exists():
                self._icon_image = tk.PhotoImage(file=str(icon_path))
                self.iconphoto(True, self._icon_image)
        except Exception:
            pass
        self.bind("<Control-Return>", self._run_current_tab)
        self.bind("<F5>", self._run_current_tab)
        self.bind("<Control-l>", lambda e: (self.toggle_log(), "break")[1])
        self.bind("<Control-k>", self.open_command_palette)
        for idx in range(min(9, len(self.notebook.tabs()))):
            self.bind(
                f"<Control-Key-{idx + 1}>",
                lambda e, i=idx: self._switch_tab(i),
            )
        self._apply_hand_cursors(self)
        self.after(30, self._fade_in)
        self.after(500, self._pulse_dot)
        self.after(80, self._animate_accent)

        # 把模块日志接到界面
        th.LOG.setLevel(logging.INFO)
        th.LOG.addHandler(GuiLogHandler(lambda msg: self.post(self.append_log, msg)))
        self.after(100, self._process_queue)
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        self.append_log("界面已就绪：在「火车/高铁」「机票」页查询，点「加入监控」后到「监控」页开始循环监控。")

    # ------------------------------------------------------------------
    # 基础设施
    # ------------------------------------------------------------------
    def _load_config(self) -> dict:
        if CONFIG_PATH.exists():
            try:
                data = json.loads(CONFIG_PATH.read_text(encoding="utf-8-sig"))
                data.setdefault("notify", {"console": True})
                data.setdefault("tasks", [])
                return data
            except Exception:
                pass
        return default_config()

    def save_config(self) -> None:
        try:
            self.config_data["notify"] = self._collect_settings()
            if hasattr(self, "t_seats"):
                self.config_data["ui_state"] = self._collect_ui_state()
            CONFIG_PATH.write_text(
                json.dumps(self.config_data, ensure_ascii=False, indent=2), encoding="utf-8"
            )
        except Exception as exc:
            self.post(self.append_log, f"保存配置失败: {exc}")

    def _collect_ui_state(self) -> dict:
        """收集各页表单内容，下次启动自动恢复（不记录下单页乘客信息）。"""
        state: dict = {}
        try:
            selected_tab = self.notebook.select()
            state["tab"] = self.notebook.index(selected_tab)
            tab_keys = {
                "train": getattr(self, "train_tab", None),
                "flight": getattr(self, "flight_tab", None),
                "route": getattr(self, "route_tab", None),
                "monitor": getattr(self, "monitor_tab", None),
                "book": getattr(self, "book_tab", None),
                "settings": getattr(self, "settings_tab", None),
                "plan": getattr(self, "plan_tab", None),
            }
            for key, tab_widget in tab_keys.items():
                if tab_widget is not None and str(selected_tab) == str(tab_widget):
                    state["tab_key"] = key
                    break
        except Exception:
            pass
        try:
            state["window"] = {
                "width": int(self.winfo_width()),
                "height": int(self.winfo_height()),
            }
        except Exception:
            pass
        state["log_collapsed"] = bool(getattr(self, "_log_collapsed", False))
        try:
            state["cart_stop_after_book"] = bool(self.cart_stop_after_book.get())
        except Exception:
            pass
        try:
            if hasattr(self, "t_seats"):
                state["train"] = {
                    "date": self.t_date.get(),
                    "from": self.t_from.get(),
                    "to": self.t_to.get(),
                    "trains": self.t_trains.get(),
                    "after": self.t_after.get(),
                    "before": self.t_before.get(),
                    "only_avail": bool(self.t_only_avail.get()),
                    "presale": bool(self.t_presale.get()),
                    "auto_book": bool(self.t_auto_book.get()),
                    "ticket_type": self.t_ticket_type.get(),
                    "train_kind": self.t_train_kind.get(),
                    "sale_time": self.t_sale_time.get(),
                    "sale_advance": self.t_sale_advance.get(),
                    "interval": self.t_interval.get(),
                    "sale_burst": bool(self.t_sale_burst.get()),
                    "seats": [name for name, var in self.t_seats.items() if var.get()],
                }
            if hasattr(self, "f_date"):
                state["flight"] = {
                    "date": self.f_date.get(),
                    "from": self.f_from.get(),
                    "to": self.f_to.get(),
                    "target": self.f_target.get(),
                    "browser": self.f_browser.get(),
                    "headless": bool(self.f_headless.get()),
                    "direct_only": bool(self.f_direct_only.get()),
                    "after": self.f_after.get(),
                    "before": self.f_before.get(),
                    "interval": self.f_interval.get(),
                }
            if hasattr(self, "p_from"):
                state["plan"] = {
                    "from": self.p_from.get(),
                    "to": self.p_to.get(),
                    "date": self.p_date.get(),
                    "seat": self.p_seat.get(),
                    "ticket_type": self.p_ticket_type.get(),
                }
            if hasattr(self, "r_mode"):
                state["route"] = {
                    "mode": self.r_mode.get(),
                    "from": self.r_from.get(),
                    "hub1": self.r_hub1.get(),
                    "hub2": self.r_hub2.get(),
                    "to": self.r_to.get(),
                    "date1": self.r_date1.get(),
                    "date2": self.r_date2.get(),
                    "date3": self.r_date3.get(),
                    "seats": self.r_seats.get(),
                    "ticket_type": self.r_ticket_type.get(),
                    "min_transfer": self.r_min_transfer.get(),
                    "max_transfer": self.r_max_transfer.get(),
                    "after": self.r_after.get(),
                    "before": self.r_before.get(),
                    "browser": self.r_browser.get(),
                    "headless": bool(self.r_headless.get()),
                    "direct_only": bool(self.r_direct_only.get()),
                    "high_speed": bool(self.r_high_speed.get()),
                    "same_day": bool(self.r_same_day.get()),
                    "strategy": self.r_strategy.get(),
                    "max_per_leg": self.r_max_per_leg.get(),
                    "price_weight": self.r_price_weight.get(),
                    "time_weight": self.r_time_weight.get(),
                    "wait_weight": self.r_wait_weight.get(),
                    "auto_open": bool(self.r_auto_open.get()),
                }
        except Exception:
            pass
        return state

    def _load_ui_state_into_ui(self) -> None:
        """恢复上次关闭时各页填写的查询条件。"""
        state = self.config_data.get("ui_state")
        if not isinstance(state, dict):
            return
        today = date_cls.today()
        default_date = (today + timedelta(days=1)).strftime("%Y-%m-%d")

        def safe_date(value, default: str) -> str:
            try:
                parsed = datetime.strptime(str(value), "%Y-%m-%d").date()
            except Exception:
                return default
            if parsed < today:
                return default
            return parsed.strftime("%Y-%m-%d")

        def safe_time(value) -> str:
            try:
                hh, mm = str(value or "").strip().split(":")
                h, m = int(hh), int(mm)
                if 0 <= h <= 23 and 0 <= m <= 59:
                    return f"{h:02d}:{m:02d}"
            except Exception:
                pass
            return ""

        def pick(value, options, default):
            return value if value in options else default

        try:
            train = state.get("train") if isinstance(state.get("train"), dict) else {}
            if train:
                self.t_date.set(safe_date(train.get("date"), default_date))
                from_s = str(train.get("from") or "").strip()
                if from_s:
                    self.t_from.set(from_s)
                to_s = str(train.get("to") or "").strip()
                if to_s:
                    self.t_to.set(to_s)
                self.t_trains.set(str(train.get("trains") or ""))
                self.t_after.set(safe_time(train.get("after")))
                self.t_before.set(safe_time(train.get("before")))
                self.t_only_avail.set(bool(train.get("only_avail", False)))
                self.t_presale.set(bool(train.get("presale", True)))
                self.t_auto_book.set(bool(train.get("auto_book", False)))
                self.t_ticket_type.set(pick(train.get("ticket_type"), th.TRAIN_TICKET_TYPES, "成人票"))
                self.t_train_kind.set(pick(train.get("train_kind"), th.TRAIN_KIND_VALUES, "全部"))
                self.t_sale_time.set(safe_time(train.get("sale_time")))
                try:
                    adv = int(train.get("sale_advance", 10))
                    if not (0 <= adv <= 3600):
                        adv = 10
                except Exception:
                    adv = 5
                self.t_sale_advance.set(str(adv))
                interval_value = str(train.get("interval") or "5")
                self.t_interval.set(
                    interval_value if interval_value in TRAIN_INTERVAL_CHOICES else "5"
                )
                self.t_sale_burst.set(bool(train.get("sale_burst", True)))
                seats = train.get("seats")
                if isinstance(seats, list):
                    valid = [s for s in seats if s in self.t_seats]
                    if valid:
                        for name, var in self.t_seats.items():
                            var.set(name in valid)

            flight = state.get("flight") if isinstance(state.get("flight"), dict) else {}
            if flight:
                self.f_date.set(safe_date(flight.get("date"), default_date))
                from_s = str(flight.get("from") or "").strip()
                if from_s:
                    self.f_from.set(from_s)
                to_s = str(flight.get("to") or "").strip()
                if to_s:
                    self.f_to.set(to_s)
                self.f_target.set(str(flight.get("target") or "400"))
                self.f_browser.set(pick(flight.get("browser"), ("auto", "chrome", "edge"), "auto"))
                self.f_headless.set(bool(flight.get("headless", True)))
                self.f_direct_only.set(bool(flight.get("direct_only", False)))
                self.f_after.set(safe_time(flight.get("after")))
                self.f_before.set(safe_time(flight.get("before")))
                interval_value = str(flight.get("interval") or "300")
                self.f_interval.set(
                    interval_value if interval_value in FLIGHT_INTERVAL_CHOICES else "300"
                )

            combo_state = state.get("combo") if isinstance(state.get("combo"), dict) else {}
            route = state.get("route") if isinstance(state.get("route"), dict) else {}
            if route:
                self.r_mode.set(pick(route.get("mode"), th.MULTI_LEG_MODES, "飞铁"))
                for key, var in (
                    ("from", self.r_from), ("hub1", self.r_hub1),
                    ("hub2", self.r_hub2), ("to", self.r_to),
                ):
                    val = str(route.get(key) or "").strip()
                    if val:
                        var.set(val)
                d1 = safe_date(route.get("date1"), default_date)
                d2 = safe_date(route.get("date2"), default_date)
                d3 = safe_date(route.get("date3"), default_date)
                try:
                    if d2 < d1:
                        d2 = d1
                    if d3 < d2:
                        d3 = d2
                except Exception:
                    pass
                self.r_date1.set(d1)
                self.r_date2.set(d2)
                self.r_date3.set(d3)
                self.r_seats.set(str(route.get("seats") or self.r_seats.get()))
                self.r_ticket_type.set(pick(route.get("ticket_type"), th.TRAIN_TICKET_TYPES, "成人票"))
                self.r_min_transfer.set(str(route.get("min_transfer") or "150"))
                self.r_max_transfer.set(str(route.get("max_transfer") or "720"))
                self.r_after.set(safe_time(route.get("after")))
                self.r_before.set(safe_time(route.get("before")))
                self.r_browser.set(pick(route.get("browser"), ("auto", "chrome", "edge"), "auto"))
                self.r_headless.set(bool(route.get("headless", True)))
                self.r_direct_only.set(bool(route.get("direct_only", False)))
                self.r_high_speed.set(bool(route.get("high_speed", False)))
                self.r_same_day.set(bool(route.get("same_day", True)))
                self.r_auto_open.set(bool(route.get("auto_open", False)))
                strategy = pick(route.get("strategy"), ROUTE_STRATEGIES, "均衡")
                preset = COMBO_PRESETS.get(strategy, (1.0, 0.2, 0.1))
                self._route_applying_preset = True
                try:
                    self.r_price_weight.set(str(route.get("price_weight") or f"{preset[0]:g}"))
                    self.r_time_weight.set(str(route.get("time_weight") or f"{preset[1]:g}"))
                    self.r_wait_weight.set(str(route.get("wait_weight") or f"{preset[2]:g}"))
                finally:
                    self._route_applying_preset = False
                self.r_strategy.set(strategy)
                self.r_max_per_leg.set(
                    pick(
                        route.get("max_per_leg"),
                        ("1", "2", "3", "5", "10", "25", "50", "不限"), "25",
                    )
                )
                try:
                    self.route_cond.configure(text=self._route_mode_title())
                    self.r_direct_check.configure(
                        state="normal" if "飞" in self.r_mode.get() else "disabled"
                    )
                    self.r_highspeed_check.configure(
                        state="normal" if "铁" in self.r_mode.get() else "disabled"
                    )
                except Exception:
                    pass
            elif combo_state:
                # 旧「套餐组合」页面的条件迁移为两段多段路线
                rail_mode = str(combo_state.get("mode") or "").startswith("铁铁")
                self.r_mode.set("铁铁" if rail_mode else "飞铁")
                for key, var in (("from", self.r_from), ("to", self.r_to)):
                    val = str(combo_state.get(key) or "").strip()
                    if val:
                        var.set(val)
                self.r_hub1.set(str(combo_state.get("hub") or self.r_hub1.get()))
                self.r_hub2.set("")
                first = safe_date(combo_state.get("flight_date"), default_date)
                second = safe_date(combo_state.get("train_date"), default_date)
                try:
                    if second < first:
                        second = first
                except Exception:
                    pass
                self.r_date1.set(first)
                self.r_date2.set(second)
                self.r_date3.set(second)
                self.r_seats.set(str(combo_state.get("seats") or self.r_seats.get()))
                self.r_ticket_type.set(pick(combo_state.get("ticket_type"), th.TRAIN_TICKET_TYPES, "成人票"))
                self.r_min_transfer.set(str(combo_state.get("min_transfer") or "150"))
                self.r_max_transfer.set(str(combo_state.get("max_transfer") or "720"))
                self.r_after.set(safe_time(combo_state.get("flight_after")))
                self.r_before.set(safe_time(combo_state.get("final_before")))
                self.r_browser.set(pick(combo_state.get("browser"), ("auto", "chrome", "edge"), "auto"))
                self.r_headless.set(bool(combo_state.get("headless", True)))
                self.r_direct_only.set(bool(combo_state.get("direct_only", False)))
                self.r_same_day.set(bool(combo_state.get("same_day", True)))
                self.r_high_speed.set(bool(combo_state.get("high_speed", False)))
                self.r_auto_open.set(bool(combo_state.get("auto_open", False)))
                strategy = pick(combo_state.get("strategy"), ROUTE_STRATEGIES, "均衡")
                preset = COMBO_PRESETS.get(strategy, (1.0, 0.2, 0.1))
                self._route_applying_preset = True
                try:
                    self.r_price_weight.set(str(combo_state.get("price_weight") or f"{preset[0]:g}"))
                    self.r_time_weight.set(str(combo_state.get("time_weight") or f"{preset[1]:g}"))
                    self.r_wait_weight.set(str(combo_state.get("wait_weight") or f"{preset[2]:g}"))
                finally:
                    self._route_applying_preset = False
                self.r_strategy.set(strategy)
                self.r_max_per_leg.set(
                    pick(
                        combo_state.get("max_per_flight"),
                        ("1", "2", "3", "5", "10", "25", "50", "不限"), "2",
                    )
                )
                try:
                    self.route_cond.configure(text=self._route_mode_title())
                    self.r_direct_check.configure(
                        state="normal" if "飞" in self.r_mode.get() else "disabled"
                    )
                    self.r_highspeed_check.configure(
                        state="normal" if "铁" in self.r_mode.get() else "disabled"
                    )
                except Exception:
                    pass

            plan_state = state.get("plan") if isinstance(state.get("plan"), dict) else {}
            if plan_state:
                self.p_from.set(str(plan_state.get("from") or self.p_from.get()).strip())
                self.p_to.set(str(plan_state.get("to") or self.p_to.get()).strip())
                self.p_date.set(safe_date(plan_state.get("date"), default_date))
                self.p_seat.set(
                    str(plan_state.get("seat") or self.p_seat.get())
                    if str(plan_state.get("seat") or "") in th.SEAT_CODES
                    else "二等座"
                )
                self.p_ticket_type.set(
                    pick(plan_state.get("ticket_type"), th.TRAIN_TICKET_TYPES, "成人票")
                )

            if "cart_stop_after_book" in state:
                try:
                    self.cart_stop_after_book.set(bool(state.get("cart_stop_after_book")))
                except Exception:
                    pass

            tab_key = state.get("tab_key")
            tab_keys = {
                "train": self.train_tab, "flight": self.flight_tab,
                "route": self.route_tab, "monitor": self.monitor_tab,
                "book": self.book_tab, "settings": self.settings_tab,
                "plan": self.plan_tab,
            }
            restored_tab = False
            if tab_key == "combo":
                try:
                    self.notebook.select(self.route_tab)
                    restored_tab = True
                except Exception:
                    pass
            elif isinstance(tab_key, str) and tab_key in tab_keys:
                try:
                    self.notebook.select(tab_keys[tab_key])
                    restored_tab = True
                except Exception:
                    pass
            if not restored_tab:
                tab = state.get("tab")
                if isinstance(tab, int):
                    # 旧版 7 页布局（含套餐组合 + 多段路线）的页签索引整体左移 1；
                    # 更早的 6 页布局（只有套餐组合）与合并后的索引一致。
                    if tab_key is None and isinstance(state.get("route"), dict) and tab >= 3:
                        tab -= 1
                    if 0 <= tab < len(self.notebook.tabs()):
                        self.notebook.select(tab)

            win = state.get("window") if isinstance(state.get("window"), dict) else {}
            if win:
                try:
                    w = int(win.get("width") or 0)
                    h = int(win.get("height") or 0)
                    screen_w, screen_h = self.winfo_screenwidth(), self.winfo_screenheight()
                    if 960 <= w <= screen_w - 40 and 620 <= h <= screen_h - 80:
                        x = max(0, (screen_w - w) // 2)
                        y = max(0, (screen_h - h) // 2)
                        self.geometry(f"{w}x{h}+{x}+{y}")
                except Exception:
                    pass
            collapsed = state.get("log_collapsed")
            if isinstance(collapsed, bool) and collapsed != getattr(self, "_log_collapsed", False):
                try:
                    self.toggle_log()
                except Exception:
                    pass
        except Exception:
            pass

    def post(self, fn, *args) -> None:
        self.ui_queue.put((fn, args))

    def _process_queue(self) -> None:
        if self._closing:
            return
        try:
            while True:
                fn, args = self.ui_queue.get_nowait()
                try:
                    fn(*args)
                except Exception:
                    traceback.print_exc()
        except queue.Empty:
            pass
        try:
            self.after(100, self._process_queue)
        except Exception:
            pass

    def append_log(self, text: str) -> None:
        text = str(text).rstrip()
        upper = text.upper()
        tag = ""
        if "ERROR" in upper or "失败" in text:
            tag = "error"
        elif "WARNING" in upper or "提示" in text or "注意" in text:
            tag = "warn"
        elif "成功" in text or "就绪" in text or "最优" in text:
            tag = "ok"
        elif "INFO" in upper:
            tag = "accent"
        self.log_text.configure(state="normal")
        self.log_text.insert("end", text + "\n", tag)
        lines = int(self.log_text.index("end-1c").split(".")[0])
        if lines > 1000:
            self.log_text.delete("1.0", f"{lines - 800}.0")
        self.log_text.see("end")
        self.log_text.configure(state="disabled")

    def clear_log(self) -> None:
        self.log_text.configure(state="normal")
        self.log_text.delete("1.0", "end")
        self.log_text.configure(state="disabled")

    def toggle_log(self) -> None:
        """收起/展开底部日志区，给表格腾出更多空间。"""
        self._log_collapsed = not getattr(self, "_log_collapsed", False)
        if self._log_collapsed:
            self.log_body.pack_forget()
            self.log_toggle_btn.configure(text="展开日志")
        else:
            self.log_body.pack(fill="both", expand=True)
            self.log_toggle_btn.configure(text="收起日志")

    def _switch_tab(self, idx: int):
        try:
            if 0 <= idx < len(self.notebook.tabs()):
                self.notebook.select(idx)
        except Exception:
            pass
        return "break"

    def _set_header_status(self, text: str, color: str = "#94a3b8") -> None:
        try:
            self.header_status.set(text)
            self._status_color = color
            self._pulse_active = text == "监控运行中"
            if self._header_status_item is not None:
                self.header_canvas.itemconfigure(self._header_status_item, text=text, fill=color)
                bbox = self.header_canvas.bbox(self._header_status_item)
                if bbox and self._header_dot_id is not None:
                    cx = bbox[0] - 12
                    self.header_canvas.coords(self._header_dot_id, cx - 4, 34, cx + 4, 42)
            if not self._pulse_active and self._header_dot_id is not None:
                self.header_canvas.itemconfigure(self._header_dot_id, fill=color)
        except Exception:
            pass

    # ------------------------------------------------------------------
    # 标题栏动态极光 / 玻璃光泽
    # ------------------------------------------------------------------
    def _draw_header(self, force: bool = False) -> None:
        try:
            if not hasattr(self, "header_canvas") or not self.header_canvas.winfo_exists():
                return
            width = max(1, self.header_canvas.winfo_width())
            if force or not self._header_built or width != self._header_width:
                self._build_header_items(width)
            self._update_header_bg()
        except Exception:
            pass

    def _build_header_items(self, width: int) -> None:
        c = self.header_canvas
        c.delete("all")
        steps = 64
        seg = max(1.0, width / steps)
        self._header_bg_items = []
        for i in range(steps):
            item = c.create_rectangle(
                i * seg, 0, (i + 1) * seg + 1, 76, fill=HEADER_BG, outline=HEADER_BG
            )
            self._header_bg_items.append(item)
        # 玻璃质感的 Logo
        c.create_oval(22, 18, 62, 58, fill="#1d4ed8", outline="")
        c.create_oval(24, 20, 60, 56, fill=ACCENT, outline="")
        c.create_text(42, 39, text="TH", fill="white", font=("Segoe UI", 12, "bold"))
        c.create_text(
            82, 27, text="TicketHunter 抢票助手", anchor="w", fill="white",
            font=("Microsoft YaHei UI", 16, "bold"),
        )
        c.create_text(
            82, 51, text="12306 火车票/高铁票  ·  携程机票  ·  多段路线  ·  智能方案  ·  实时监控  ·  Ctrl+K 命令面板",
            anchor="w", fill="#94a3b8", font=("Microsoft YaHei UI", 9),
        )
        status_item = c.create_text(
            width - 22, 38, text=self.header_status.get(), anchor="e",
            fill=self._status_color, font=("Microsoft YaHei UI", 9),
        )
        bbox = c.bbox(status_item)
        dot_x = (bbox[0] - 12) if bbox else (width - 80)
        dot_id = c.create_oval(dot_x - 4, 34, dot_x + 4, 42, fill=self._status_color, outline="")
        self._header_status_item = status_item
        self._header_dot_id = dot_id
        self._header_built = True
        self._header_width = width

    def _header_color(self, i: int, steps: int) -> str:
        base = (15, 23, 42)
        r, g, b = _gradient_rgb(i / steps + self._accent_phase * 0.7)
        pos = (i / steps - self._accent_phase * 1.3) % 1.0
        band = max(0.0, 1.0 - abs(pos - 0.5) * 2.0)
        factor = 0.14 + 0.30 * (band ** 2)
        return _mix(base, (r, g, b), factor)

    def _update_header_bg(self) -> None:
        if not self._header_built or not self._header_bg_items:
            return
        steps = len(self._header_bg_items)
        for i, item in enumerate(self._header_bg_items):
            color = self._header_color(i, steps)
            self.header_canvas.itemconfigure(item, fill=color, outline=color)

    def _fade_in(self, alpha: float = 0.0) -> None:
        if self._closing:
            return
        alpha = min(1.0, alpha + 0.08)
        try:
            self.attributes("-alpha", alpha)
        except Exception:
            return
        if alpha < 1.0:
            self.after(20, lambda: self._fade_in(alpha))

    def _draw_accent(self) -> None:
        try:
            width = self.accent_line.winfo_width()
            if width <= 1:
                return
            self.accent_line.delete("all")
            steps = 48
            seg = width / steps
            for i in range(steps):
                r, g, b = _gradient_rgb(i / steps + self._accent_phase)
                pos = (i / steps - self._accent_phase * 1.5) % 1.0
                band = max(0.0, 1.0 - abs(pos - 0.5) * 2.0)
                lift = band ** 2
                r = min(255, int(r + (255 - r) * 0.65 * lift))
                g = min(255, int(g + (255 - g) * 0.65 * lift))
                b = min(255, int(b + (255 - b) * 0.65 * lift))
                color = "#%02x%02x%02x" % (r, g, b)
                self.accent_line.create_rectangle(
                    i * seg, 0, (i + 1) * seg + 1, 4, fill=color, outline=color
                )
        except Exception:
            pass

    def _fade_window(self, win, target: float = 0.97, step: int = 0, steps: int = 8) -> None:
        try:
            if not win.winfo_exists():
                return
            frac = min(1.0, step / max(1, steps))
            win.attributes("-alpha", target * frac)
        except Exception:
            return
        if step < steps:
            self.after(16, lambda: self._fade_window(win, target, step + 1, steps))

    def _animate_accent(self) -> None:
        if self._closing:
            return
        self._accent_phase = (self._accent_phase + 0.006) % 1.0
        self._draw_accent()
        self._update_header_bg()
        self.after(80, self._animate_accent)

    def _pulse_dot(self) -> None:
        if self._closing:
            return
        try:
            if self._pulse_active:
                self._pulse_phase = not self._pulse_phase
                fill = "#22c55e" if self._pulse_phase else "#166534"
            else:
                fill = self._status_color
            if self._header_dot_id is not None:
                self.header_canvas.itemconfigure(self._header_dot_id, fill=fill)
        except Exception:
            pass
        self.after(550, self._pulse_dot)

    def _start_activity(self) -> None:
        self._activity_count += 1
        if self._activity_count == 1:
            try:
                self.activity_bar.pack(fill="x")
                self.activity_bar.start(12)
            except Exception:
                pass

    def _stop_activity(self) -> None:
        self._activity_count = max(0, self._activity_count - 1)
        if self._activity_count == 0:
            try:
                self.activity_bar.stop()
                self.activity_bar.pack_forget()
            except Exception:
                pass

    def _bind_style_hover(self, widget, base_style: str, hover_style: str) -> None:
        def on_enter(_e, w=widget, h=hover_style):
            try:
                if "disabled" not in w.state():
                    w.configure(style=h)
            except Exception:
                pass

        def on_leave(_e, w=widget, b=base_style):
            try:
                w.configure(style=b)
            except Exception:
                pass

        widget.bind("<Enter>", on_enter, add="+")
        widget.bind("<Leave>", on_leave, add="+")

    def _apply_hand_cursors(self, widget) -> None:
        for child in widget.winfo_children():
            if isinstance(child, (ttk.Button, ttk.Checkbutton, ttk.Combobox, tk.Button)):
                try:
                    child.configure(cursor="hand2")
                except Exception:
                    pass
            if isinstance(child, ttk.Button):
                try:
                    base_style = str(child.cget("style") or "TButton")
                except Exception:
                    base_style = "TButton"
                hover_style = {
                    "Accent.TButton": "AccentHover.TButton",
                    "Danger.TButton": "DangerHover.TButton",
                    "Small.TButton": "SmallHover.TButton",
                    "TButton": "Hover.TButton",
                }.get(base_style)
                if hover_style:
                    self._bind_style_hover(child, base_style, hover_style)
            elif isinstance(child, ttk.Combobox):
                self._bind_style_hover(child, "TCombobox", "Hover.TCombobox")
            elif isinstance(child, ttk.Checkbutton):
                self._bind_style_hover(child, "TCheckbutton", "Hover.TCheckbutton")
            elif isinstance(child, ttk.Entry):
                self._bind_style_hover(child, "TEntry", "Hover.TEntry")
            elif isinstance(child, tk.Button):
                _bind_flat_hover(child)
            self._apply_hand_cursors(child)

    def _bind_tree_hover(self, tree) -> None:
        """表格行悬停高亮，模仿网页的 hover 效果。"""
        state = {"iid": ""}

        def reset(iid):
            if iid:
                try:
                    idx = tree.index(iid)
                    tree.item(iid, tags=("odd" if idx % 2 else "even",))
                except Exception:
                    pass

        def on_motion(event):
            iid = tree.identify_row(event.y)
            if iid == state["iid"]:
                return
            reset(state["iid"])
            state["iid"] = iid
            if iid:
                try:
                    tree.item(iid, tags=("hover",))
                    tree.configure(cursor="hand2")
                except Exception:
                    pass
            else:
                try:
                    tree.configure(cursor="")
                except Exception:
                    pass

        def on_leave(_event):
            reset(state["iid"])
            state["iid"] = ""
            try:
                tree.configure(cursor="")
            except Exception:
                pass

        tree.tag_configure("hover", background="#eff6ff")
        tree.bind("<Motion>", on_motion, add="+")
        tree.bind("<Leave>", on_leave, add="+")

    # ------------------------------------------------------------------
    # Toast 通知（滑入 + 淡出）
    # ------------------------------------------------------------------
    def show_toast(self, title: str, body: str = "", kind: str = "info", duration: int = 6000):
        try:
            accent = {
                "info": ACCENT, "success": "#16a34a", "warning": "#d97706", "error": "#dc2626",
            }.get(kind, ACCENT)
            width = 380
            win = tk.Toplevel(self)
            win.overrideredirect(True)
            win.attributes("-topmost", True)
            try:
                win.attributes("-alpha", 0.0)
            except Exception:
                pass
            win.configure(bg=CARD)
            outer = tk.Frame(win, bg=CARD, highlightthickness=1, highlightbackground="#cbd5e1")
            outer.pack(fill="both", expand=True)
            tk.Frame(outer, bg=accent, width=5).pack(side="left", fill="y")
            content = tk.Frame(outer, bg=CARD)
            content.pack(side="left", fill="both", expand=True, padx=12, pady=10)
            tk.Label(
                content, text=title, bg=CARD, fg=TEXT, font=("Microsoft YaHei UI", 10, "bold"),
                anchor="w",
            ).pack(fill="x")
            if body:
                tk.Label(
                    content, text=body, bg=CARD, fg=MUTED, font=("Microsoft YaHei UI", 9),
                    justify="left", anchor="w", wraplength=340,
                ).pack(fill="x", pady=(4, 0))
            win.update_idletasks()
            height = max(60, min(240, win.winfo_reqheight()))
            x = max(20, self.winfo_screenwidth() - width - 24)
            base_y = self.winfo_screenheight() - 96
            offset = sum(1 for w in self._toasts if w.winfo_exists()) * (height + 10)
            target_y = max(20, base_y - height - offset)
            win._toast_w, win._toast_h = width, height
            win.geometry(f"{width}x{height}+{x}+{target_y + 32}")

            def on_click(_event=None):
                self._close_toast(win)

            for widget in (win, outer, content) + tuple(content.winfo_children()):
                widget.bind("<Button-1>", on_click)
            self._toasts.append(win)
            self._animate_toast_in(win, x, target_y, 0, 8)
            self.after(duration, lambda: self._close_toast(win))
            return win
        except Exception:
            return None

    def _animate_toast_in(self, win, x: int, target_y: int, step: int, steps: int) -> None:
        try:
            if not win.winfo_exists():
                return
            frac = min(1.0, step / max(1, steps))
            y = int(target_y + (1.0 - frac) * 32)
            win.geometry(f"{win._toast_w}x{win._toast_h}+{x}+{y}")
            win.attributes("-alpha", 0.25 + 0.75 * frac)
        except Exception:
            return
        if step < steps:
            self.after(16, lambda: self._animate_toast_in(win, x, target_y, step + 1, steps))

    def _close_toast(self, win) -> None:
        try:
            if not win.winfo_exists() or getattr(win, "_closing_toast", False):
                return
            if win in self._toasts:
                self._toasts.remove(win)
            win._closing_toast = True
        except Exception:
            return

        def fade(alpha: float) -> None:
            try:
                if not win.winfo_exists():
                    return
                alpha -= 0.12
                if alpha <= 0:
                    win.destroy()
                    return
                win.attributes("-alpha", alpha)
                self.after(16, lambda: fade(alpha))
            except Exception:
                try:
                    win.destroy()
                except Exception:
                    pass

        fade(1.0)

    # ------------------------------------------------------------------
    # 命令面板（Ctrl+K）
    # ------------------------------------------------------------------
    def open_command_palette(self, event=None):
        if self._palette_win is not None and self._palette_win.winfo_exists():
            try:
                self._palette_win.lift()
                self._palette_entry.focus_set()
            except Exception:
                pass
            return "break"

        commands = [
            ("切换到火车/高铁", "Ctrl+1", lambda: self._switch_tab(0)),
            ("切换到机票", "Ctrl+2", lambda: self._switch_tab(1)),
            ("切换到多段路线", "Ctrl+3", lambda: self._switch_tab(2)),
            ("切换到监控", "Ctrl+4", lambda: self._switch_tab(3)),
            ("切换到下单", "Ctrl+5", lambda: self._switch_tab(4)),
            ("切换到设置", "Ctrl+6", lambda: self._switch_tab(5)),
        ("切换到智能方案", "Ctrl+7", lambda: self._switch_tab(6)),
            ("查询火车票", "执行当前页 12306 余票查询", self.query_trains),
            ("查询机票", "执行当前页携程航班查询", self.query_flights),
            ("搜索多段路线", "执行多段路线搜索（1~3 段，飞/铁任意组合，含空铁/铁铁）", self.query_route),
            ("按权重重排路线", "用当前权重重排已抓到的多段方案", self._rescore_routes),
            ("开始监控", "开始循环监控任务", self.start_monitor),
            ("停止监控", "停止循环监控任务", self.stop_monitor),
            ("载入选中监控条件", "把监控页选中的任务回填到对应页", self.load_selected_task),
            ("一键提速现有任务", "把已启用火车任务间隔降到 5 秒并开启开售抢票", self.speed_up_tasks),
            ("上移选中监控任务", "提前监控/预抢候选顺序", lambda: self.move_selected_task(-1)),
            ("下移选中监控任务", "推后监控/预抢候选顺序", lambda: self.move_selected_task(1)),
            ("收起/展开日志", "Ctrl+L", self.toggle_log),
            ("清空日志", "清除底部运行日志", self.clear_log),
            ("退出", "关闭 TicketHunter", self._on_close),
        ]
        win = tk.Toplevel(self)
        self._palette_win = win
        win.title("命令面板")
        win.transient(self)
        win.attributes("-topmost", True)
        win.configure(bg=HEADER_BG)
        try:
            win.configure(highlightthickness=1, highlightbackground="#334155")
        except Exception:
            pass
        try:
            win.attributes("-alpha", 0.0)
        except Exception:
            pass
        win.resizable(False, False)
        width, height = 580, 410
        sx = max(0, self.winfo_rootx() + (self.winfo_width() - width) // 2)
        sy = max(0, self.winfo_rooty() + 86)
        win.geometry(f"{width}x{height}+{sx}+{sy}")
        self._fade_window(win, 0.97)

        head = tk.Frame(win, bg=HEADER_BG)
        head.pack(fill="x", padx=14, pady=(12, 6))
        tk.Label(
            head, text="命令面板", bg=HEADER_BG, fg="#f8fafc",
            font=("Microsoft YaHei UI", 12, "bold"),
        ).pack(side="left")
        tk.Label(
            head, text="↑↓ 选择   Enter 执行   Esc 关闭", bg=HEADER_BG, fg="#64748b",
            font=("Microsoft YaHei UI", 8),
        ).pack(side="right")
        entry = tk.Entry(
            win, bg="#1e293b", fg="#f8fafc", insertbackground="#f8fafc", relief="flat",
            font=("Microsoft YaHei UI", 11), highlightthickness=1,
            highlightbackground="#334155", highlightcolor=ACCENT,
        )
        entry.pack(fill="x", padx=14, pady=(0, 8))
        listbox = tk.Listbox(
            win, bg=HEADER_BG, fg="#e2e8f0", selectbackground=ACCENT,
            selectforeground="white", activestyle="none", relief="flat",
            highlightthickness=0, font=("Microsoft YaHei UI", 10), height=11,
        )
        listbox.pack(fill="both", expand=True, padx=14, pady=(0, 10))
        self._palette_entry = entry
        self._palette_matches = commands

        def refresh(_event=None):
            if _event is not None and getattr(_event, "keysym", "") in (
                "Up", "Down", "Return", "Escape", "Tab",
                "Shift_L", "Shift_R", "Control_L", "Control_R",
            ):
                return
            q = entry.get().strip().lower()
            matches = [c for c in commands if not q or q in c[0].lower() or q in c[1].lower()]
            listbox.delete(0, "end")
            for title, desc, _callback in matches:
                listbox.insert("end", f"  {title}      · {desc}")
            self._palette_matches = matches
            if matches:
                listbox.selection_set(0)
                listbox.activate(0)

        def run(_event=None):
            sel = listbox.curselection()
            if not sel:
                return "break"
            matches = self._palette_matches
            if sel[0] >= len(matches):
                return "break"
            callback = matches[sel[0]][2]
            close()
            try:
                callback()
            except Exception:
                pass
            return "break"

        def close(_event=None):
            try:
                win.destroy()
            except Exception:
                pass
            self._palette_win = None

        def on_down(_event=None):
            if listbox.size() == 0:
                return "break"
            sel = listbox.curselection()
            idx = (sel[0] + 1) % listbox.size() if sel else 0
            listbox.selection_clear(0, "end")
            listbox.selection_set(idx)
            listbox.activate(idx)
            return "break"

        def on_up(_event=None):
            if listbox.size() == 0:
                return "break"
            sel = listbox.curselection()
            idx = (sel[0] - 1) % listbox.size() if sel else 0
            listbox.selection_clear(0, "end")
            listbox.selection_set(idx)
            listbox.activate(idx)
            return "break"

        entry.bind("<KeyRelease>", refresh)
        entry.bind("<Down>", on_down)
        entry.bind("<Up>", on_up)
        entry.bind("<Return>", run)
        win.bind("<Escape>", close)
        listbox.bind("<Double-1>", run)
        win.protocol("WM_DELETE_WINDOW", close)
        refresh()
        entry.focus_set()
        return "break"

    def _run_current_tab(self, event=None):
        """Ctrl+Enter / F5：执行当前标签页的主查询。"""
        try:
            current = self.notebook.select()
            if current == str(self.train_tab):
                self.query_trains()
            elif current == str(self.flight_tab):
                self.query_flights()
            elif current == str(self.route_tab):
                self.query_route()
            elif current == str(self.plan_tab):
                self.query_plans()
        except Exception:
            pass
        return "break"

    def _setup_style(self) -> None:
        style = ttk.Style(self)
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        font = ("Microsoft YaHei UI", 10)
        bold = ("Microsoft YaHei UI", 10, "bold")
        style.configure(".", background=BG, foreground=TEXT, font=font)
        style.configure("TFrame", background=BG)
        style.configure("TLabel", background=BG, foreground=TEXT, font=font)
        style.configure("Muted.TLabel", background=BG, foreground=MUTED, font=("Microsoft YaHei UI", 9))
        style.configure(
            "TLabelframe", background=BG, bordercolor=BORDER, lightcolor=BORDER,
            darkcolor=BORDER, relief="solid", borderwidth=1,
        )
        style.configure(
            "TLabelframe.Label", background=BG, foreground=ACCENT, font=bold,
        )
        style.configure(
            "TButton", font=font, padding=(14, 7), background="#e2e8f0",
            foreground=TEXT, borderwidth=0, focusthickness=0,
        )
        style.map(
            "TButton",
            background=[("pressed", "#b6c2d2"), ("active", "#cbd5e1"), ("disabled", "#eef2f7")],
            foreground=[("disabled", "#94a3b8")],
        )
        style.configure(
            "Accent.TButton", font=bold, padding=(16, 7), background=ACCENT,
            foreground="#ffffff", borderwidth=0, focusthickness=0,
        )
        style.map(
            "Accent.TButton",
            background=[("pressed", "#1e40af"), ("active", ACCENT_DARK), ("disabled", "#93c5fd")],
            foreground=[("disabled", "#eff6ff")],
        )
        style.configure(
            "Danger.TButton", font=font, padding=(14, 7), background="#fee2e2",
            foreground="#b91c1c", borderwidth=0, focusthickness=0,
        )
        style.map(
            "Danger.TButton",
            background=[("pressed", "#fca5a5"), ("active", "#fecaca"), ("disabled", "#f8fafc")],
            foreground=[("disabled", "#fca5a5")],
        )
        # 悬停高光状态：通过 <Enter>/<Leave> 切换，模仿玻璃反光
        style.configure(
            "Hover.TButton", font=font, padding=(14, 7), background="#d3dbe7",
            foreground=TEXT, borderwidth=0, focusthickness=0,
        )
        style.map(
            "Hover.TButton",
            background=[
                ("pressed", "#b6c2d2"), ("active", "#d3dbe7"), ("disabled", "#eef2f7"),
            ],
            foreground=[("disabled", "#94a3b8")],
        )
        style.configure(
            "AccentHover.TButton", font=bold, padding=(16, 7), background="#3b82f6",
            foreground="#ffffff", borderwidth=0, focusthickness=0,
        )
        style.map(
            "AccentHover.TButton",
            background=[
                ("pressed", "#1e40af"), ("active", "#3b82f6"), ("disabled", "#93c5fd"),
            ],
            foreground=[("disabled", "#eff6ff")],
        )
        style.configure(
            "DangerHover.TButton", font=font, padding=(14, 7), background="#fecaca",
            foreground="#991b1b", borderwidth=0, focusthickness=0,
        )
        style.map(
            "DangerHover.TButton",
            background=[
                ("pressed", "#fca5a5"), ("active", "#fecaca"), ("disabled", "#f8fafc"),
            ],
            foreground=[("disabled", "#fca5a5")],
        )
        style.configure(
            "Small.TButton", font=("Microsoft YaHei UI", 9), padding=(6, 2),
            background="#e2e8f0", foreground=TEXT, borderwidth=0, focusthickness=0,
        )
        style.map(
            "Small.TButton",
            background=[("pressed", "#b6c2d2"), ("active", "#cbd5e1")],
        )
        style.configure(
            "SmallHover.TButton", font=("Microsoft YaHei UI", 9), padding=(6, 2),
            background="#cbd5e1", foreground=TEXT, borderwidth=0, focusthickness=0,
        )
        style.map(
            "SmallHover.TButton",
            background=[
                ("pressed", "#b6c2d2"), ("active", "#cbd5e1"), ("disabled", "#eef2f7"),
            ],
            foreground=[("disabled", "#94a3b8")],
        )
        style.configure("TCheckbutton", background=BG, font=font, foreground=TEXT)
        style.map("TCheckbutton", background=[("active", BG)])
        style.configure("TRadiobutton", background=BG, font=font, foreground=TEXT)
        style.configure(
            "TEntry", fieldbackground=CARD, foreground=TEXT, padding=5,
            bordercolor=BORDER, lightcolor=BORDER, darkcolor=BORDER,
        )
        style.map("TEntry", bordercolor=[("focus", ACCENT)], lightcolor=[("focus", ACCENT)])
        style.configure(
            "TCombobox", fieldbackground=CARD, foreground=TEXT, padding=4,
            bordercolor=BORDER, lightcolor=BORDER, darkcolor=BORDER,
        )
        style.map(
            "TCombobox",
            fieldbackground=[("readonly", CARD)],
            foreground=[("readonly", TEXT)],
            bordercolor=[("focus", ACCENT)],
        )
        style.configure(
            "Hover.TCheckbutton", background="#e2edff", foreground=ACCENT_DARK, font=font,
        )
        style.map("Hover.TCheckbutton", background=[("active", "#e2edff")])
        style.configure(
            "Hover.TEntry", fieldbackground="#f6faff", foreground=TEXT, padding=5,
            bordercolor=ACCENT, lightcolor=ACCENT, darkcolor=ACCENT,
        )
        style.map(
            "Hover.TEntry",
            bordercolor=[("focus", ACCENT)],
            lightcolor=[("focus", ACCENT)],
            fieldbackground=[("readonly", "#f6faff")],
        )
        style.configure(
            "Hover.TCombobox", fieldbackground="#f4f8ff", foreground=TEXT, padding=4,
            bordercolor=ACCENT, lightcolor=ACCENT, darkcolor=ACCENT,
        )
        style.map(
            "Hover.TCombobox",
            fieldbackground=[("readonly", "#f4f8ff")],
            foreground=[("readonly", TEXT)],
            bordercolor=[("focus", ACCENT)],
        )
        style.configure(
            "Treeview", font=("Microsoft YaHei UI", 9), rowheight=31,
            background=CARD, fieldbackground=CARD, foreground=TEXT,
            bordercolor=BORDER, borderwidth=0,
        )
        style.map(
            "Treeview",
            background=[("selected", "#dbeafe")],
            foreground=[("selected", "#1e3a8a")],
        )
        style.configure(
            "Treeview.Heading", font=("Microsoft YaHei UI", 9, "bold"),
            background="#eaf0f8", foreground="#334155", relief="flat", padding=(6, 6),
        )
        style.map("Treeview.Heading", background=[("active", "#dde7f4")])
        style.configure("TNotebook", background=BG, borderwidth=0, tabmargins=(0, 8, 0, 0))
        style.configure(
            "TNotebook.Tab", font=font, padding=(20, 9), background="#e2e8f0",
            foreground="#475569", borderwidth=0,
        )
        style.map(
            "TNotebook.Tab",
            background=[("selected", CARD), ("active", "#e9eef6")],
            foreground=[("selected", ACCENT), ("active", "#1e293b")],
        )
        style.configure(
            "Accent.Horizontal.TProgressbar", troughcolor="#e2e8f0",
            background=ACCENT, bordercolor="#e2e8f0", lightcolor=ACCENT,
            darkcolor=ACCENT, thickness=4,
        )
        # 将复选框选中标记从 clam 默认的 × 换成 √（使用自定义图片）
        try:
            off_img = tk.PhotoImage(master=self, file=str(RESOURCE_DIR / "check_off.png"))
            on_img = tk.PhotoImage(master=self, file=str(RESOURCE_DIR / "check_on.png"))
            style.element_create(
                "Checkmark.indicator", "image", off_img, ("selected", on_img),
                border=0, sticky="",
            )
            check_layout = [
                ("Checkbutton.padding", {"sticky": "nswe", "children": [
                    ("Checkmark.indicator", {"side": "left", "sticky": ""}),
                    ("Checkbutton.focus", {"side": "left", "sticky": "w", "children": [
                        ("Checkbutton.label", {"sticky": "nswe"}),
                    ]}),
                ]}),
            ]
            style.layout("TCheckbutton", check_layout)
            style.layout("Hover.TCheckbutton", check_layout)
            self._check_off_img = off_img
            self._check_on_img = on_img
        except Exception:
            pass

    def _build_ui(self) -> None:
        # 标题栏使用 Canvas 绘制：动态极光渐变 + 玻璃光泽（替代原来的静态 Frame）
        self.header_status = tk.StringVar(value="监控未运行")
        self._header_built = False
        self._header_width = 0
        self._header_bg_items: list[int] = []
        self._header_status_item = None
        self._header_dot_id = None
        self.header_canvas = tk.Canvas(self, height=76, bg=HEADER_BG, highlightthickness=0)
        self.header_canvas.pack(side="top", fill="x")
        self.header_canvas.bind("<Configure>", lambda e: self._draw_header())

        # 标题栏下方动态光带
        self.accent_line = tk.Canvas(self, height=4, bg=HEADER_BG, highlightthickness=0)
        self.accent_line.pack(side="top", fill="x")
        self.accent_line.bind("<Configure>", lambda e: self._draw_accent())

        # 查询进行中的进度条（固定占位，避免布局跳动）
        activity_holder = tk.Frame(self, height=4, bg=BG)
        activity_holder.pack(side="top", fill="x", padx=14, pady=(6, 0))
        activity_holder.pack_propagate(False)
        self.activity_bar = ttk.Progressbar(
            activity_holder, mode="indeterminate", style="Accent.Horizontal.TProgressbar"
        )

        # 底部日志区（所有页共享）
        log_frame = tk.Frame(self, bg=HEADER_BG, highlightthickness=1, highlightbackground="#1e293b")
        log_frame.pack(side="bottom", fill="x", padx=14, pady=(0, 12))
        log_top = tk.Frame(log_frame, bg=HEADER_BG)
        log_top.pack(fill="x")
        tk.Label(
            log_top, text="运行日志", bg=HEADER_BG, fg="#cbd5e1",
            font=("Microsoft YaHei UI", 9, "bold"),
        ).pack(side="left", padx=10, pady=(6, 2))
        tk.Button(
            log_top, text="清空", command=self.clear_log, bg="#1e293b", fg="#cbd5e1",
            activebackground="#334155", activeforeground="white", relief="flat",
            bd=0, cursor="hand2", font=("Microsoft YaHei UI", 8), padx=10, pady=1,
        ).pack(side="right", padx=4, pady=(4, 2))
        self.log_toggle_btn = tk.Button(
            log_top, text="收起日志", command=self.toggle_log, bg="#1e293b", fg="#cbd5e1",
            activebackground="#334155", activeforeground="white", relief="flat",
            bd=0, cursor="hand2", font=("Microsoft YaHei UI", 8), padx=10, pady=1,
        )
        self.log_toggle_btn.pack(side="right", padx=4, pady=(4, 2))
        self.log_body = tk.Frame(log_frame, bg=HEADER_BG)
        self.log_body.pack(fill="both", expand=True)
        self.log_text = tk.Text(
            self.log_body, height=5, state="disabled", wrap="word",
            bg=HEADER_BG, fg="#e2e8f0", insertbackground="#e2e8f0",
            font=("Consolas", 9), relief="flat", padx=10, pady=4,
            selectbackground="#1d4ed8",
        )
        self.log_text.pack(side="left", fill="both", expand=True)
        log_scroll = ttk.Scrollbar(self.log_body, orient="vertical", command=self.log_text.yview)
        log_scroll.pack(side="right", fill="y")
        self.log_text.configure(yscrollcommand=log_scroll.set)
        self._log_collapsed = False
        self.log_text.tag_configure("error", foreground="#fca5a5")
        self.log_text.tag_configure("warn", foreground="#fcd34d")
        self.log_text.tag_configure("ok", foreground="#86efac")
        self.log_text.tag_configure("accent", foreground="#93c5fd")
        if self.winfo_screenheight() < 900:
            # 小屏默认收起日志，让表格多显示几行；点「展开日志」即可查看
            self._log_collapsed = True
            self.log_body.pack_forget()
            self.log_toggle_btn.configure(text="展开日志")

        self.notebook = ttk.Notebook(self)
        self.notebook.pack(fill="both", expand=True, padx=12, pady=(10, 6))

        self.train_tab = ttk.Frame(self.notebook, padding=10)
        self.flight_tab = ttk.Frame(self.notebook, padding=10)
        self.route_tab = ttk.Frame(self.notebook, padding=10)
        self.monitor_tab = ttk.Frame(self.notebook, padding=10)
        self.book_tab = ttk.Frame(self.notebook, padding=10)
        self.settings_tab = ttk.Frame(self.notebook, padding=10)
        self.plan_tab = ttk.Frame(self.notebook, padding=10)
        self.notebook.add(self.train_tab, text="火车/高铁")
        self.notebook.add(self.flight_tab, text="机票")
        self.notebook.add(self.route_tab, text="多段路线")
        self.notebook.add(self.monitor_tab, text="监控")
        self.notebook.add(self.book_tab, text="下单")
        self.notebook.add(self.settings_tab, text="设置")
        self.notebook.add(self.plan_tab, text="智能方案")

        self._build_train_tab()
        self._build_flight_tab()
        self._build_route_tab()
        self._build_monitor_tab()
        self._build_book_tab()
        self._build_settings_tab()
        self._build_plan_tab()

    def _entry_row(self, parent, items, row, pad=0):
        """items: [(label, var, width[, kind][, values]), ...]；kind 可为 date/time/combo。"""
        for col, item in enumerate(items):
            label, var, width = item[:3]
            kind = item[3] if len(item) > 3 else "entry"
            ttk.Label(parent, text=label).grid(row=row, column=col * 2, sticky="e", padx=(pad, 4), pady=4)
            if kind == "date":
                widget = self._build_date_picker(parent, var, width)
            elif kind == "time":
                widget = self._build_time_picker(parent, var, width)
            elif kind == "combo":
                values = item[4] if len(item) > 4 else ()
                widget = ttk.Combobox(
                    parent, textvariable=var, values=values, width=width, state="readonly",
                )
            else:
                widget = ttk.Entry(parent, textvariable=var, width=width)
            widget.grid(row=row, column=col * 2 + 1, sticky="w", padx=(0, 12), pady=4)

    def _build_date_picker(self, parent, var, width=12):
        frame = ttk.Frame(parent)
        entry = ttk.Entry(frame, textvariable=var, width=width, state="readonly", cursor="hand2", takefocus=0)
        entry.pack(side="left")
        btn = ttk.Button(
            frame, text="▾", width=2, style="Small.TButton", cursor="hand2", takefocus=0,
            command=lambda: self._open_date_picker(var, entry),
        )
        btn.pack(side="left", padx=(2, 0))
        entry.bind("<Button-1>", lambda e, v=var, w=entry: self._open_date_picker(v, w))
        return frame

    def _build_time_picker(self, parent, var, width=8):
        frame = ttk.Frame(parent)
        entry = ttk.Entry(frame, textvariable=var, width=width, state="readonly", cursor="hand2", takefocus=0)
        entry.pack(side="left")
        btn = ttk.Button(
            frame, text="▾", width=2, style="Small.TButton", cursor="hand2", takefocus=0,
            command=lambda: self._open_time_picker(var, entry),
        )
        btn.pack(side="left", padx=(2, 0))
        entry.bind("<Button-1>", lambda e, v=var, w=entry: self._open_time_picker(v, w))
        return frame

    def _open_date_picker(self, var: tk.StringVar, anchor):
        try:
            if self._time_panel is not None and self._time_panel.winfo_exists():
                self._time_panel.close()
        except Exception:
            pass
        try:
            if self._calendar_popup is not None and self._calendar_popup.winfo_exists():
                self._calendar_popup.close()
        except Exception:
            pass
        self._calendar_popup = CalendarPanel(self, var, anchor, on_close=self._on_calendar_closed)
        return "break"

    def _open_time_picker(self, var: tk.StringVar, anchor):
        try:
            if self._calendar_popup is not None and self._calendar_popup.winfo_exists():
                self._calendar_popup.close()
        except Exception:
            pass
        try:
            if self._time_panel is not None and self._time_panel.winfo_exists():
                self._time_panel.close()
        except Exception:
            pass
        self._time_panel = TimePanel(self, var, anchor, on_close=self._on_time_closed)
        return "break"

    def _on_calendar_closed(self):
        self._calendar_popup = None

    def _on_time_closed(self):
        self._time_panel = None

    def _tree_with_scroll(self, parent, columns, widths):
        frame = ttk.Frame(parent)
        frame.pack(fill="both", expand=True, pady=(8, 6))
        tree = ttk.Treeview(frame, columns=columns, show="headings", selectmode="browse", height=5)
        vsb = ttk.Scrollbar(frame, orient="vertical", command=tree.yview)
        hsb = ttk.Scrollbar(frame, orient="horizontal", command=tree.xview)
        tree.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)
        tree.grid(row=0, column=0, sticky="nsew")
        vsb.grid(row=0, column=1, sticky="ns")
        hsb.grid(row=1, column=0, sticky="ew")
        frame.rowconfigure(0, weight=1)
        frame.columnconfigure(0, weight=1)
        for col, width in zip(columns, widths):
            tree.column(col, width=width, minwidth=60, anchor="center")
        tree.tag_configure("odd", background="#f8fafc")
        tree.tag_configure("even", background="#ffffff")
        self._bind_tree_hover(tree)
        return tree

    # ------------------------------------------------------------------
    # 火车票页
    # ------------------------------------------------------------------
    def _build_train_tab(self) -> None:
        tab = self.train_tab
        default_date = (date_cls.today() + timedelta(days=1)).strftime("%Y-%m-%d")
        self.t_date = tk.StringVar(value=default_date)
        self.t_from = tk.StringVar(value="北京")
        self.t_to = tk.StringVar(value="上海")
        self.t_trains = tk.StringVar(value="")
        self.t_after = tk.StringVar(value="")
        self.t_before = tk.StringVar(value="")
        self.t_only_avail = tk.BooleanVar(value=False)
        self.t_presale = tk.BooleanVar(value=True)
        self.t_auto_book = tk.BooleanVar(value=False)
        self.t_ticket_type = tk.StringVar(value="成人票")
        self.t_train_kind = tk.StringVar(value="全部")
        self.t_sale_time = tk.StringVar(value="")
        self.t_sale_advance = tk.StringVar(value="10")
        self.t_interval = tk.StringVar(value="5")
        self.t_sale_burst = tk.BooleanVar(value=True)
        self.t_status = tk.StringVar(value="输入条件后点击「查询余票」")
        self.t_seats = {name: tk.BooleanVar(value=name in ("二等座", "一等座")) for name in TRAIN_SEATS}

        cond = ttk.LabelFrame(tab, text="查询条件", padding=10)
        cond.pack(fill="x")
        self._entry_row(
            cond,
            [
                ("日期", self.t_date, 12, "date"),
                ("出发站", self.t_from, 10),
                ("到达站", self.t_to, 10),
                ("车次(可选,逗号分隔)", self.t_trains, 16),
            ],
            row=0,
        )
        self._entry_row(
            cond,
            [
                ("发车不早于", self.t_after, 8, "time"),
                ("发车不晚于", self.t_before, 8, "time"),
                ("车次类型", self.t_train_kind, 9, "combo", th.TRAIN_KIND_VALUES),
                ("开售时间", self.t_sale_time, 8, "time"),
                ("提前(秒)", self.t_sale_advance, 5),
            ],
            row=1,
        )
        seat_frame = ttk.Frame(cond)
        seat_frame.grid(row=2, column=0, columnspan=8, sticky="w", pady=(4, 0))
        ttk.Label(seat_frame, text="乘客票种:").pack(side="left", padx=(0, 4))
        ttk.Combobox(
            seat_frame, textvariable=self.t_ticket_type, values=th.TRAIN_TICKET_TYPES,
            width=8, state="readonly",
        ).pack(side="left", padx=(0, 14))
        ttk.Label(seat_frame, text="席别:").pack(side="left", padx=(0, 6))
        for name in TRAIN_SEATS_COMMON:
            ttk.Checkbutton(seat_frame, text=name, variable=self.t_seats[name]).pack(side="left", padx=(0, 8))
        more_seat = ttk.Menubutton(seat_frame, text="更多席别")
        more_menu = tk.Menu(more_seat, tearoff=0)
        for name in TRAIN_SEATS_MORE:
            more_menu.add_checkbutton(label=name, variable=self.t_seats[name])
        more_seat.configure(menu=more_menu)
        more_seat.pack(side="left", padx=(0, 8))
        ttk.Checkbutton(seat_frame, text="只看有票", variable=self.t_only_avail).pack(side="left", padx=(16, 0))
        ttk.Checkbutton(seat_frame, text="预售监控预抢", variable=self.t_presale).pack(side="left", padx=(14, 0))
        ttk.Checkbutton(seat_frame, text="命中自动下单", variable=self.t_auto_book).pack(side="left", padx=(8, 0))
        monitor_row = ttk.Frame(cond)
        monitor_row.grid(row=3, column=0, columnspan=10, sticky="w", pady=(4, 0))
        ttk.Label(monitor_row, text="监控间隔(秒):").pack(side="left", padx=(0, 4))
        ttk.Combobox(
            monitor_row, textvariable=self.t_interval, values=TRAIN_INTERVAL_CHOICES,
            width=5, state="readonly",
        ).pack(side="left", padx=(0, 12))
        ttk.Checkbutton(
            monitor_row, text="开售抢票（阶梯提速，最长5分钟）", variable=self.t_sale_burst
        ).pack(side="left", padx=(0, 12))
        ttk.Label(
            monitor_row, text="开售时间需填对；间隔过小可能触发 12306 风控",
            foreground="#6b7280",
        ).pack(side="left")

        btn_frame = ttk.Frame(tab)
        btn_frame.pack(fill="x", pady=(8, 0))
        self.train_query_btn = ttk.Button(
            btn_frame, text="查询余票", style="Accent.TButton", command=self.query_trains
        )
        self.train_query_btn.pack(side="left")
        ttk.Button(btn_frame, text="加入监控", command=self.add_train_task).pack(side="left", padx=8)
        ttk.Button(
            btn_frame, text="智能抢票", style="Accent.TButton", command=self.make_smart_ticket
        ).pack(side="left", padx=(0, 8))
        ttk.Button(btn_frame, text="填入下单页", command=self.fill_book_tab).pack(side="left")
        ttk.Label(btn_frame, text="双击车次打开购票页 · 预售任务未开售自动等待", foreground="#6b7280").pack(side="left", padx=16)
        ttk.Label(btn_frame, textvariable=self.t_status).pack(side="right")

        cols = ["code", "from", "dep", "to", "arr", "dur"] + [f"seat{i}" for i in range(len(TRAIN_SEATS))]
        widths = [80, 90, 70, 90, 70, 70] + [70] * len(TRAIN_SEATS)
        self.train_tree = self._tree_with_scroll(tab, cols, widths)
        self.train_tree.bind("<Double-1>", self._on_train_double_click)

    def _selected_train_seats(self) -> list[str]:
        seats = [name for name in TRAIN_SEATS if self.t_seats[name].get()]
        return seats or ["二等座"]

    def _ask_train_presale_action(self, message: str) -> str:
        """查询遇到未开售日期时，让用户直接选择等待/智能抢票，避免发无效查询。"""
        dialog = tk.Toplevel(self)
        dialog.title("火车票尚未开售")
        dialog.transient(self)
        dialog.resizable(False, False)
        dialog.configure(bg=BG)
        main = ttk.Frame(dialog, padding=14)
        main.pack(fill="both", expand=True)
        ttk.Label(
            main,
            text=message
            + "\n\n现在向 12306 查询只会得到未开售的错误页。"
            "可以先加入监控，开售后自动查询/下单；或者用智能抢票一次设置多个备选日期。",
            wraplength=520, justify="left",
        ).pack(anchor="w")
        choice = tk.StringVar(value="cancel")

        def pick(value: str) -> None:
            choice.set(value)
            try:
                dialog.grab_release()
            except Exception:
                pass
            dialog.destroy()

        buttons = ttk.Frame(main)
        buttons.pack(fill="x", pady=(14, 0))
        ttk.Button(
            buttons, text="加入监控并等待", style="Accent.TButton",
            command=lambda: pick("monitor"),
        ).pack(side="left")
        ttk.Button(
            buttons, text="智能抢票（多日期）", command=lambda: pick("smart"),
        ).pack(side="left", padx=8)
        ttk.Button(buttons, text="取消", command=lambda: pick("cancel")).pack(side="right")
        dialog.protocol("WM_DELETE_WINDOW", lambda: pick("cancel"))
        dialog.update_idletasks()
        dialog_w = max(600, dialog.winfo_reqwidth())
        x = self.winfo_rootx() + max(0, (self.winfo_width() - dialog_w) // 2)
        y = self.winfo_rooty() + max(0, (self.winfo_height() - dialog.winfo_reqheight()) // 2)
        dialog.geometry(f"+{x}+{y}")
        dialog.grab_set()
        self.wait_window(dialog)
        return choice.get()

    def _train_query_presale_guard(self, date_s: str, from_s: str, to_s: str) -> bool:
        sale_time = self.t_sale_time.get().strip()
        if sale_time and not self._valid_time(sale_time):
            messagebox.showerror("时间错误", "开售时间格式应为 HH:MM，或留空表示 00:00", parent=self)
            return False
        try:
            sale_advance = int(self.t_sale_advance.get().strip() or 0)
        except ValueError:
            messagebox.showerror("条件错误", "提前秒数需要是整数", parent=self)
            return False
        try:
            info = th.train_presale_info(
                date_s, sale_time=sale_time, advance_seconds=sale_advance
            )
        except Exception:
            return True
        if info.get("on_sale"):
            return True
        sale_dt = info.get("sale_datetime")
        sale_text = sale_dt.strftime("%Y-%m-%d %H:%M") if sale_dt else str(info.get("sale_date") or date_s)
        action = self._ask_train_presale_action(
            f"{date_s} {from_s}→{to_s} 尚未开售，预计 {sale_text} 开售"
            "（具体以 12306 车站起售时间为准）。"
        )
        if action == "monitor":
            if not self.t_presale.get():
                self.t_presale.set(True)
            self.add_train_task(start_monitor_after=True)
        elif action == "smart":
            self.make_smart_ticket()
        else:
            self.t_status.set("尚未开售，未查询")
        return False

    def query_trains(self) -> None:
        if self.train_query_thread and self.train_query_thread.is_alive():
            return
        date_s = self.t_date.get().strip()
        if not self._valid_date(date_s):
            messagebox.showerror("日期错误", "日期格式应为 YYYY-MM-DD，例如 2026-01-20")
            return
        from_s, to_s = self.t_from.get().strip(), self.t_to.get().strip()
        if not from_s or not to_s:
            messagebox.showerror("条件错误", "请填写出发站和到达站")
            return
        if not self._train_query_presale_guard(date_s, from_s, to_s):
            return
        seats = self._selected_train_seats()
        ticket_type = self.t_ticket_type.get()
        purpose = th.TICKET_PURPOSE_CODES.get(ticket_type, "ADULT")
        train_filter = {x.upper() for x in th.split_csv(self.t_trains.get())}
        train_kind = self.t_train_kind.get()
        after, before = self.t_after.get().strip(), self.t_before.get().strip()
        only_avail = self.t_only_avail.get()
        self._start_activity()
        self.train_query_btn.configure(state="disabled", text="正在查询")
        self.t_status.set("查询中…")

        def worker():
            try:
                client = th.Train12306(stations_file=str(STATIONS_FILE))
                fc = client.station_code(from_s)
                tc = client.station_code(to_s)
                trains = client.query(date_s, fc, tc, purpose_codes=purpose)
                result = []
                for t in trains:
                    if not th.train_kind_ok(t.code, train_kind):
                        continue
                    if train_filter and t.code.upper() not in train_filter:
                        continue
                    if after and t.start_time < after:
                        continue
                    if before and t.start_time > before:
                        continue
                    if only_avail and not any(t.avail_ok(s) for s in seats):
                        continue
                    result.append(t)
                self.post(self._render_train_results, result, seats, date_s, ticket_type)
            except Exception as exc:
                self.post(self._train_query_failed, str(exc))
            finally:
                self.post(lambda: self.train_query_btn.configure(state="normal", text="查询余票"))
                self.post(self._stop_activity)

        self.train_query_thread = threading.Thread(target=worker, daemon=True)
        self.train_query_thread.start()

    def _render_train_results(self, trains: list, seats: list[str], date_s: str, ticket_type: str = "成人票") -> None:
        self.train_results = trains
        self.train_view = (list(seats), date_s, ticket_type)
        self.train_rows.clear()
        cols = ["code", "from", "dep", "to", "arr", "dur"] + [f"seat{i}" for i in range(len(seats))]
        self.train_tree.configure(columns=cols, show="headings")
        headings = {
            "code": "车次", "from": "出发站", "dep": "出发", "to": "到达站",
            "arr": "到达", "dur": "历时",
        }
        widths = {"code": 80, "from": 90, "dep": 70, "to": 90, "arr": 70, "dur": 70}
        for col in cols:
            if col.startswith("seat"):
                idx = int(col[4:])
                self.train_tree.heading(
                    col, text=seats[idx], command=lambda c=col: self._sort_train(c)
                )
                self.train_tree.column(col, width=112, minwidth=60, anchor="center")
            else:
                self.train_tree.heading(
                    col, text=headings[col], command=lambda c=col: self._sort_train(c)
                )
                self.train_tree.column(col, width=widths[col], minwidth=60, anchor="center")
        for row_idx, t in enumerate(trains):
            seat_cells = []
            for s in seats:
                avail = t.seats.get(s, "")
                price = t.price_for(s, ticket_type)
                seat_cells.append(f"{avail} ¥{price:g}" if avail and price is not None else avail)
            values = [t.code, t.from_station, t.start_time, t.to_station, t.arrive_time, t.duration] + seat_cells
            iid = self.train_tree.insert(
                "", "end", values=values, tags=("odd" if row_idx % 2 else "even",)
            )
            self.train_rows[iid] = {"date": date_s, "train": t, "seats": seats}
        self.t_status.set(f"共 {len(trains)} 趟（{date_s}，{ticket_type}）")
        if not trains:
            self.post(self.append_log, "未查询到符合条件的车次，可放宽席别/车次/时间条件再试。")

    def _sort_train(self, col: str) -> None:
        if not self.train_results or not self.train_view:
            return
        if self.train_sort_col == col:
            self.train_sort_rev = not self.train_sort_rev
        else:
            self.train_sort_col = col
            self.train_sort_rev = False
        seats, date_s, ticket_type = self.train_view
        if col.startswith("seat"):
            idx = int(col[4:])
            if idx >= len(seats):
                return
            seat = seats[idx]
            key = lambda t: (1 if t.avail_ok(seat) else 0, t.price_for(seat, ticket_type) or 0)
            label = seat
        else:
            keys = {
                "code": lambda t: t.code, "from": lambda t: t.from_station,
                "dep": lambda t: t.start_time, "to": lambda t: t.to_station,
                "arr": lambda t: t.arrive_time, "dur": lambda t: t.duration,
            }
            key = keys.get(col)
            if key is None:
                return
            label = {"code": "车次", "from": "出发站", "dep": "出发", "to": "到达站",
                     "arr": "到达", "dur": "历时"}[col]
        self.train_results.sort(key=key, reverse=self.train_sort_rev)
        self._render_train_results(self.train_results, list(seats), date_s, ticket_type)
        self.t_status.set(
            f"按「{label}」排序{'降序' if self.train_sort_rev else '升序'}，共 {len(self.train_results)} 趟"
        )

    def _train_query_failed(self, message: str) -> None:
        self.t_status.set("查询失败")
        self.append_log(f"火车票查询失败: {message}")
        messagebox.showerror("查询失败", message)

    def _on_train_double_click(self, event) -> None:
        iid = self.train_tree.identify_row(event.y)
        if not iid or iid not in self.train_rows:
            return
        info = self.train_rows[iid]
        t = info["train"]
        date_s = info["date"]
        url = (
            "https://kyfw.12306.cn/otn/leftTicket/init?linktypeid=dc"
            f"&fs={quote(t.from_station)},{t.from_telecode}"
            f"&ts={quote(t.to_station)},{t.to_telecode}"
            f"&date={date_s}&flag=N,N,Y"
        )
        try:
            webbrowser.open(url)
        except Exception as exc:
            self.append_log(f"打开浏览器失败: {exc}")

    def _train_form_settings(self) -> dict | None:
        date_s = self.t_date.get().strip()
        if not self._valid_date(date_s):
            messagebox.showerror("日期错误", "日期格式应为 YYYY-MM-DD")
            return None
        from_s, to_s = self.t_from.get().strip(), self.t_to.get().strip()
        if not from_s or not to_s:
            messagebox.showerror("条件错误", "请填写出发站和到达站")
            return None
        seats = self._selected_train_seats()
        ticket_type = self.t_ticket_type.get()
        presale_wait = bool(self.t_presale.get())
        auto_book = bool(self.t_auto_book.get())
        sale_time = self.t_sale_time.get().strip()
        if sale_time and not self._valid_time(sale_time):
            messagebox.showerror("时间错误", "开售时间格式应为 HH:MM，或留空表示 00:00")
            return None
        try:
            sale_advance = int(self.t_sale_advance.get().strip() or 0)
        except ValueError:
            messagebox.showerror("条件错误", "提前秒数需要是整数")
            return None
        if not (0 <= sale_advance <= 3600):
            messagebox.showerror("条件错误", "提前秒数应在 0~3600 之间")
            return None
        interval_value = self.t_interval.get().strip() or "5"
        if interval_value not in TRAIN_INTERVAL_CHOICES:
            messagebox.showerror("条件错误", "监控间隔请选择列表中的值")
            return None
        return {
            "date": date_s,
            "from": from_s,
            "to": to_s,
            "seats": seats,
            "ticket_type": ticket_type,
            "presale_wait": presale_wait,
            "auto_book": auto_book,
            "sale_time": sale_time,
            "sale_advance": sale_advance,
            "interval": int(interval_value),
            "sale_burst": bool(self.t_sale_burst.get()),
            "train_kind": self.t_train_kind.get(),
            "trains": th.split_csv(self.t_trains.get()),
            "depart_after": self.t_after.get().strip(),
            "depart_before": self.t_before.get().strip(),
        }

    def add_train_task(
        self,
        dates: list[str] | None = None,
        auto_book_override: bool | None = None,
        presale_wait_override: bool | None = None,
        start_monitor_after: bool = False,
        smart: bool = False,
        form_settings: dict | None = None,
        sale_time_override: str | None = None,
    ) -> list[str]:
        """加入单个监控任务；dates 不为空时可一次加入多个备选日期（智能抢票）。"""
        base = dict(form_settings) if form_settings is not None else self._train_form_settings()
        if base is None:
            return []
        if sale_time_override is not None:
            base["sale_time"] = sale_time_override
        date_list = list(dict.fromkeys(dates or [base["date"]]))
        for date_s in date_list:
            if not self._valid_date(date_s):
                messagebox.showerror("日期错误", f"备选日期格式应为 YYYY-MM-DD: {date_s}")
                return []
        auto_book = base["auto_book"] if auto_book_override is None else bool(auto_book_override)
        presale_wait = (
            base["presale_wait"] if presale_wait_override is None
            else bool(presale_wait_override)
        )
        ticket_type = base["ticket_type"]
        seats = base["seats"]
        sale_time = base["sale_time"]
        train_kind = base["train_kind"]
        suffix = f" {ticket_type}" if ticket_type != "成人票" else ""
        if presale_wait:
            suffix += " 预售"
        if presale_wait and sale_time:
            suffix += f" 开售{sale_time}"
        if auto_book:
            suffix += " 自动下单"
        if train_kind != "全部":
            suffix += f" {train_kind}"
        if smart:
            suffix += " 智能"
        tasks = self.config_data.setdefault("tasks", [])
        existing_names = {str(task.get("name", "")) for task in tasks}
        added: list[str] = []
        for date_s in date_list:
            name = f"{base['from']}→{base['to']} {date_s} {'/'.join(seats)}{suffix}"
            if name in existing_names:
                continue
            task = {
                "type": "train",
                "name": name,
                "date": date_s,
                "from": base["from"],
                "to": base["to"],
                "seats": seats,
                "ticket_type": ticket_type,
                "train_kind": train_kind,
                "presale_wait": presale_wait,
                "sale_time": sale_time,
                "sale_advance": base["sale_advance"],
                "auto_book": auto_book,
                "trains": base["trains"],
                "depart_after": base["depart_after"],
                "depart_before": base["depart_before"],
                "allow_waitlist": True,
                "min_count": 1,
                "enabled": True,
                "interval": base["interval"],
                "sale_burst": base["sale_burst"],
                "auto_open": False,
            }
            tasks.append(task)
            existing_names.add(name)
            added.append(name)
        if not added:
            messagebox.showinfo("提示", "这些监控任务已经存在，未重复添加。", parent=self)
            return []
        self.save_config()
        self.refresh_tasks()
        self.notebook.select(self.monitor_tab)
        if len(added) > 1:
            self.append_log(f"已加入 {len(added)} 个智能备选监控任务（按顺序优先）")
        else:
            self.append_log(f"已加入监控: {added[0]}")
        if start_monitor_after:
            self._activate_monitor_for_new_tasks()
            return added
        monitor_running = bool(self.monitor_thread and self.monitor_thread.is_alive())
        if monitor_running:
            self.append_log("提示：监控正在运行，新任务需停止并重新开始监控后才会被检查。")
            self.show_toast(
                "已加入监控",
                "监控正在运行：新任务需要停止并重新开始监控后才会被检查。",
                kind="warning", duration=3800,
            )
        elif auto_book and not self.book_logged_in:
            self.show_toast(
                "已加入监控",
                "自动下单需要先在「下单」页扫码登录 12306；未登录时命中只会提醒。",
                kind="warning", duration=3600,
            )
        else:
            self.show_toast(
                "已加入监控",
                f"{len(added)} 个任务" if len(added) > 1 else added[0],
                kind="info", duration=2400,
            )
        return added

    def _ask_smart_ticket_options(self, settings: dict, ready_reason: str) -> tuple[str, str]:
        """返回 (monitor/book/cancel, 日期模式)。"""
        dialog = tk.Toplevel(self)
        dialog.title("智能抢票（多日期备选）")
        dialog.transient(self)
        dialog.resizable(False, False)
        dialog.configure(bg=BG)
        main = ttk.Frame(dialog, padding=14)
        main.pack(fill="both", expand=True)
        trains_text = "/".join(settings["trains"]) if settings["trains"] else "全部"
        text = (
            "按当前查询条件创建多个备选任务，自动查询并优先处理靠前日期：\n\n"
            f"区段：{settings['from']} → {settings['to']}\n"
            f"当前日期：{settings['date']}\n"
            f"车次：{trains_text}；席别：{'/'.join(settings['seats'])}；"
            f"票种：{settings['ticket_type']}\n\n"
            "多个日期/车次/席别都有票时，程序按任务顺序选择第一个可购票方案。"
            "自动下单成功后，默认跳过其它智能备选任务，避免重复订单。\n"
            "未开售日期会开启预售等待；请确认「开售时间」已填对，否则会按开售日 00:00 处理。\n"
            "加入后会自动开始监控（若已在监控会询问是否重启）。"
        )
        if ready_reason:
            text += f"\n\n自动下单当前不可用：{ready_reason}"
        ttk.Label(main, text=text, wraplength=560, justify="left").pack(anchor="w")
        mode_var = tk.StringVar(value="after2")
        mode_box = ttk.LabelFrame(main, text="备选日期", padding=8)
        mode_box.pack(fill="x", pady=(10, 0))
        for value, label in (
            ("base", "仅当前日期"),
            ("after2", "当前日期 + 后 2 天"),
            ("around1", "当前日期前后 1 天"),
            ("around3", "当前日期前后 3 天"),
        ):
            ttk.Radiobutton(
                mode_box, text=label, value=value, variable=mode_var,
            ).pack(side="left", padx=(0, 14))
        action_var = tk.StringVar(value="cancel")

        def pick(value: str) -> None:
            action_var.set(value)
            try:
                dialog.grab_release()
            except Exception:
                pass
            dialog.destroy()

        buttons = ttk.Frame(main)
        buttons.pack(fill="x", pady=(14, 0))
        ttk.Button(
            buttons, text="仅监控并开始", command=lambda: pick("monitor"),
        ).pack(side="left")
        ttk.Button(
            buttons, text="自动下单并开始", style="Accent.TButton",
            command=lambda: pick("book"),
        ).pack(side="left", padx=8)
        ttk.Button(buttons, text="取消", command=lambda: pick("cancel")).pack(side="right")
        dialog.protocol("WM_DELETE_WINDOW", lambda: pick("cancel"))
        dialog.update_idletasks()
        dialog_w = max(640, dialog.winfo_reqwidth())
        x = self.winfo_rootx() + max(0, (self.winfo_width() - dialog_w) // 2)
        y = self.winfo_rooty() + max(0, (self.winfo_height() - dialog.winfo_reqheight()) // 2)
        dialog.geometry(f"+{x}+{y}")
        dialog.grab_set()
        self.wait_window(dialog)
        return action_var.get(), mode_var.get()

    def make_smart_ticket(self) -> None:
        """同程式多备选：多日期 + 多车次/席别 + 自动下单 + 预售等待。"""
        if self.smart_thread and self.smart_thread.is_alive():
            messagebox.showinfo("提示", "正在识别车站起售时间，请稍候。", parent=self)
            return
        settings = self._train_form_settings()
        if settings is None:
            return
        try:
            base_day = datetime.strptime(settings["date"], "%Y-%m-%d").date()
        except ValueError:
            return
        if base_day < date_cls.today():
            messagebox.showerror("日期错误", "智能抢票的当前日期不能早于今天。", parent=self)
            return
        reason = self._auto_book_ready_reason()
        action, mode = self._ask_smart_ticket_options(settings, reason)
        if action == "cancel":
            return
        auto_book = action == "book"
        if auto_book and reason:
            messagebox.showwarning("自动下单条件未满足", reason, parent=self)
            try:
                self.notebook.select(self.book_tab)
            except Exception:
                pass
            return
        dates = th.smart_train_dates(settings["date"], mode, date_cls.today())
        if not dates:
            messagebox.showwarning("日期错误", "没有可用的备选日期。", parent=self)
            return
        if self.smart_thread and self.smart_thread.is_alive():
            messagebox.showinfo("提示", "正在识别车站起售时间，请稍候。", parent=self)
            return
        needs_infer = not settings["sale_time"] and any(
            not th.train_presale_info(item).get("on_sale") for item in dates
        )
        if not needs_infer:
            self._finish_smart_ticket_add(settings, dates, auto_book, "")
            return
        self.t_status.set("正在自动识别车站起售时间…")
        self.append_log("[智能抢票] 正在识别 12306 车站起售时间…")

        def worker() -> None:
            hhmm = ""
            try:
                hhmm = self._infer_train_sale_hhmm(settings)
            except Exception as exc:
                th.LOG.warning("智能抢票识别起售时间失败: %s", exc)
            self.post(self._finish_smart_ticket_add, settings, dates, auto_book, hhmm)

        self.smart_thread = threading.Thread(target=worker, daemon=True)
        self.smart_thread.start()

    def _infer_train_sale_hhmm(self, settings: dict) -> str:
        """用同一区间当前可售日期的 sale_time 推测车站每日起售时间。"""
        client = th.Train12306(stations_file=str(STATIONS_FILE))
        from_code = client.station_code(settings["from"])
        to_code = client.station_code(settings["to"])
        purpose = th.TICKET_PURPOSE_CODES.get(settings["ticket_type"], "ADULT")
        for offset in (1, 2, 0):
            proxy_date = (date_cls.today() + timedelta(days=offset)).strftime("%Y-%m-%d")
            try:
                trains = client.query(proxy_date, from_code, to_code, purpose_codes=purpose)
            except Exception:
                continue
            hhmm = th.infer_station_sale_hhmm(trains)
            if hhmm:
                return hhmm
        return ""

    def _finish_smart_ticket_add(
        self, settings: dict, dates: list[str], auto_book: bool, inferred_hhmm: str,
    ) -> None:
        self.smart_thread = None
        self.t_status.set("")
        sale_time = settings["sale_time"]
        if not sale_time and inferred_hhmm:
            sale_time = inferred_hhmm
            settings["sale_time"] = sale_time
            self.t_sale_time.set(sale_time)
            self.append_log(f"[智能抢票] 自动识别车站起售时间：{sale_time}")
        elif not sale_time and inferred_hhmm == "":
            future_presale = any(
                not th.train_presale_info(item).get("on_sale") for item in dates
            )
            if future_presale:
                self.append_log(
                    "[智能抢票] 未能自动识别车站起售时间；"
                    "未开售日期将按 00:00 等待，请留意实际起售时间。"
                )
        added = self.add_train_task(
            dates=dates,
            auto_book_override=auto_book,
            presale_wait_override=True,
            start_monitor_after=True,
            smart=True,
            form_settings=settings,
            sale_time_override=sale_time or "",
        )
        if added:
            self.append_log(
                f"[智能抢票] 已创建 {len(added)} 个备选日期任务"
                f"（{'命中自动下单' if auto_book else '仅监控'}）："
                + "、".join(dates)
            )

    def fill_book_tab(self) -> None:
        selection = self.train_tree.selection()
        date_s = self.t_date.get().strip()
        from_s = self.t_from.get().strip()
        to_s = self.t_to.get().strip()
        train_code = ""
        seat = self._selected_train_seats()[0]
        if selection and selection[0] in self.train_rows:
            info = self.train_rows[selection[0]]
            train_code = info["train"].code
            if info["seats"]:
                seat = info["seats"][0]
            self.append_log(f"已把 {train_code} 填入下单页")
        self.b_date.set(date_s)
        self.b_from.set(from_s)
        self.b_to.set(to_s)
        if train_code:
            self.b_train.set(train_code)
        self.b_seat.set(seat)
        self.b_ticket_type.set(self.t_ticket_type.get())
        self.notebook.select(self.book_tab)

    # ------------------------------------------------------------------
    # 机票页
    # ------------------------------------------------------------------
    def _build_flight_tab(self) -> None:
        tab = self.flight_tab
        default_date = (date_cls.today() + timedelta(days=1)).strftime("%Y-%m-%d")
        self.f_date = tk.StringVar(value=default_date)
        self.f_from = tk.StringVar(value="北京")
        self.f_to = tk.StringVar(value="上海")
        self.f_target = tk.StringVar(value="400")
        self.f_browser = tk.StringVar(value="auto")
        self.f_headless = tk.BooleanVar(value=True)
        self.f_direct_only = tk.BooleanVar(value=False)
        self.f_after = tk.StringVar(value="")
        self.f_before = tk.StringVar(value="")
        self.f_interval = tk.StringVar(value="300")
        self.f_status = tk.StringVar(value="输入条件后点击「查询机票」")

        cond = ttk.LabelFrame(tab, text="查询条件", padding=10)
        cond.pack(fill="x")
        self._entry_row(
            cond,
            [
                ("日期", self.f_date, 12, "date"),
                ("出发城市", self.f_from, 10),
                ("到达城市", self.f_to, 10),
                ("目标价(元)", self.f_target, 8),
            ],
            row=0,
        )
        row1 = ttk.Frame(cond)
        row1.grid(row=1, column=0, columnspan=8, sticky="w", pady=(4, 0))
        ttk.Label(row1, text="起飞不早于:").pack(side="left", padx=(0, 4))
        self._build_time_picker(row1, self.f_after, 8).pack(side="left", padx=(0, 12))
        ttk.Label(row1, text="起飞不晚于:").pack(side="left", padx=(0, 4))
        self._build_time_picker(row1, self.f_before, 8).pack(side="left", padx=(0, 16))
        ttk.Label(row1, text="浏览器:").pack(side="left", padx=(0, 4))
        ttk.Combobox(
            row1, textvariable=self.f_browser, values=("auto", "chrome", "edge"),
            width=8, state="readonly",
        ).pack(side="left", padx=(0, 16))
        ttk.Checkbutton(row1, text="无头模式（不显示浏览器窗口）", variable=self.f_headless).pack(side="left")
        ttk.Checkbutton(row1, text="只看直飞", variable=self.f_direct_only).pack(side="left", padx=(16, 0))
        row2 = ttk.Frame(cond)
        row2.grid(row=2, column=0, columnspan=8, sticky="w", pady=(4, 0))
        ttk.Label(row2, text="监控间隔(秒):").pack(side="left", padx=(0, 4))
        ttk.Combobox(
            row2, textvariable=self.f_interval, values=FLIGHT_INTERVAL_CHOICES,
            width=5, state="readonly",
        ).pack(side="left", padx=(0, 12))
        ttk.Label(row2, text="航班监控依赖浏览器，不建议设得太频繁", foreground="#6b7280").pack(side="left")

        btn_frame = ttk.Frame(tab)
        btn_frame.pack(fill="x", pady=(8, 0))
        self.flight_query_btn = ttk.Button(
            btn_frame, text="查询机票", style="Accent.TButton", command=self.query_flights
        )
        self.flight_query_btn.pack(side="left")
        ttk.Button(btn_frame, text="加入监控", command=self.add_flight_task).pack(side="left", padx=8)
        ttk.Label(btn_frame, text="双击某条航班可打开携程购票页", foreground="#6b7280").pack(side="left", padx=16)
        ttk.Label(btn_frame, textvariable=self.f_status).pack(side="right")

        cols = ["flight", "airline", "from", "dep", "to", "arr", "trans", "price"]
        widths = [160, 150, 110, 60, 110, 60, 60, 80]
        self.flight_tree = self._tree_with_scroll(tab, cols, widths)
        for col, title in zip(cols, ["航班", "航司", "出发", "出发时间", "到达", "到达时间", "中转", "价格"]):
            self.flight_tree.heading(col, text=title, command=lambda c=col: self._sort_flight(c))
        self.flight_tree.bind("<Double-1>", self._on_flight_double_click)

    def query_flights(self) -> None:
        if self.flight_query_thread and self.flight_query_thread.is_alive():
            return
        date_s = self.f_date.get().strip()
        if not self._valid_date(date_s):
            messagebox.showerror("日期错误", "日期格式应为 YYYY-MM-DD")
            return
        from_city, to_city = self.f_from.get().strip(), self.f_to.get().strip()
        if not from_city or not to_city:
            messagebox.showerror("条件错误", "请填写出发和到达城市")
            return
        try:
            target = int(self.f_target.get().strip() or 0)
        except ValueError:
            messagebox.showerror("条件错误", "目标价需要是整数")
            return
        browser = self.f_browser.get()
        headless = self.f_headless.get()
        direct_only = bool(self.f_direct_only.get())
        after, before = self.f_after.get().strip(), self.f_before.get().strip()
        self._start_activity()
        self.flight_query_btn.configure(state="disabled", text="正在查询")
        self.f_status.set("查询中（首次启动浏览器稍慢）…")

        def worker():
            client = None
            try:
                from_code = th.ctrip_city_code(from_city)
                to_code = th.ctrip_city_code(to_city)
                client = th.FlightClient(headless=headless, browser=browser)
                flights = client.query(from_code, to_code, date_s)
                if direct_only:
                    flights = [f for f in flights if int(f.get("transfers", 0)) == 0]
                if after or before:
                    flights = [
                        f for f in flights
                        if (not after or str(f.get("dep_time", "")) >= after)
                        and (not before or str(f.get("dep_time", "")) <= before)
                    ]
                flights.sort(key=lambda x: x["price"])
                self.post(self._render_flight_results, flights, from_code, to_code, date_s, target)
            except Exception as exc:
                self.post(self._flight_query_failed, str(exc))
            finally:
                self.post(lambda: self.flight_query_btn.configure(state="normal", text="查询机票"))
                self.post(self._stop_activity)
                if client is not None:
                    client.close()

        self.flight_query_thread = threading.Thread(target=worker, daemon=True)
        self.flight_query_thread.start()

    def _render_flight_results(
        self, flights: list[dict], from_code: str, to_code: str, date_s: str, target: int,
        announce: bool = True,
    ) -> None:
        self.flight_results = flights
        self.flight_view = (from_code, to_code, date_s, target)
        for iid in self.flight_tree.get_children():
            self.flight_tree.delete(iid)
        for row_idx, f in enumerate(flights):
            self.flight_tree.insert(
                "", "end",
                values=[
                    f["flight_no"], f["airline"], f["from"], f["dep_time"],
                    f["to"], f["arr_time"], f["transfers"], f"{f['price']}元",
                ],
                tags=("odd" if row_idx % 2 else "even",),
            )
        if not announce:
            return
        if flights:
            cheapest = flights[0]
            msg = f"共 {len(flights)} 个航班，最低 {cheapest['price']} 元（{cheapest['flight_no']}）"
            if target and cheapest["price"] <= target:
                msg += f"  ✅ 已达到目标价 {target} 元"
            self.f_status.set(msg)
            self.append_log(f"机票查询完成: {msg}")
        else:
            self.f_status.set("未获取到航班数据")
            self.append_log("机票查询未获取到数据（可能被风控或无该航线）")

    def _sort_flight(self, col: str) -> None:
        if not self.flight_results:
            return
        keys = {
            "flight": lambda f: f["flight_no"], "airline": lambda f: f["airline"],
            "from": lambda f: f["from"], "dep": lambda f: f["dep_time"],
            "to": lambda f: f["to"], "arr": lambda f: f["arr_time"],
            "trans": lambda f: f["transfers"], "price": lambda f: f["price"],
        }
        key = keys.get(col)
        if key is None:
            return
        if self.flight_sort_col == col:
            self.flight_sort_rev = not self.flight_sort_rev
        else:
            self.flight_sort_col = col
            self.flight_sort_rev = False
        self.flight_results.sort(key=key, reverse=self.flight_sort_rev)
        if self.flight_view:
            self._render_flight_results(self.flight_results, *self.flight_view, announce=False)
        label = {
            "flight": "航班", "airline": "航司", "from": "出发", "dep": "出发时间",
            "to": "到达", "arr": "到达时间", "trans": "中转", "price": "价格",
        }[col]
        self.f_status.set(
            f"按「{label}」排序{'降序' if self.flight_sort_rev else '升序'}，共 {len(self.flight_results)} 个航班"
        )

    def _flight_query_failed(self, message: str) -> None:
        self.f_status.set("查询失败")
        self.append_log(f"机票查询失败: {message}")
        messagebox.showerror("查询失败", message)

    def _on_flight_double_click(self, event) -> None:
        item = self.flight_tree.identify_row(event.y)
        if not item:
            return
        values = self.flight_tree.item(item, "values")
        if not values:
            return
        try:
            from_code = th.ctrip_city_code(self.f_from.get().strip())
            to_code = th.ctrip_city_code(self.f_to.get().strip())
            url = (
                f"https://flights.ctrip.com/online/list/oneway-{from_code}-{to_code}"
                f"?depdate={self.f_date.get().strip()}"
            )
            webbrowser.open(url)
        except Exception as exc:
            self.append_log(f"打开携程页面失败: {exc}")

    def add_flight_task(self) -> None:
        date_s = self.f_date.get().strip()
        if not self._valid_date(date_s):
            messagebox.showerror("日期错误", "日期格式应为 YYYY-MM-DD")
            return
        from_city, to_city = self.f_from.get().strip(), self.f_to.get().strip()
        if not from_city or not to_city:
            messagebox.showerror("条件错误", "请填写出发和到达城市")
            return
        try:
            target = int(self.f_target.get().strip() or 0)
        except ValueError:
            messagebox.showerror("条件错误", "目标价需要是整数")
            return
        if target <= 0:
            messagebox.showwarning("条件错误", "请填写一个大于 0 的目标价（机票监控依赖目标价）")
            return
        interval_value = self.f_interval.get().strip() or "300"
        if interval_value not in FLIGHT_INTERVAL_CHOICES:
            messagebox.showerror("条件错误", "航班监控间隔请选择列表中的值")
            return
        interval = int(interval_value)
        task = {
            "type": "flight",
            "name": f"{from_city}→{to_city} {date_s} 机票",
            "date": date_s,
            "from": from_city,
            "to": to_city,
            "target_price": target,
            "drop_percent": 10,
            "enabled": True,
            "interval": interval,
            "headless": self.f_headless.get(),
            "browser": self.f_browser.get(),
            "direct_only": bool(self.f_direct_only.get()),
            "depart_after": self.f_after.get().strip(),
            "depart_before": self.f_before.get().strip(),
        }
        self.config_data.setdefault("tasks", []).append(task)
        self.save_config()
        self.refresh_tasks()
        self.notebook.select(self.monitor_tab)
        self.append_log(f"已加入监控: {task['name']}")
        if self.monitor_thread and self.monitor_thread.is_alive():
            self.append_log("提示：监控正在运行，新任务需停止并重新开始监控后才会被检查。")
            self.show_toast(
                "已加入监控",
                "监控正在运行：新任务需要停止并重新开始监控后才会被检查。",
                kind="warning", duration=3800,
            )
        else:
            self.show_toast("已加入监控", task["name"], kind="info", duration=2400)

    # ------------------------------------------------------------------
    # 多段路线（1~3 段，飞/铁任意组合）
    # ------------------------------------------------------------------
    def _route_mode_title(self) -> str:
        pattern = self.r_mode.get().strip() if getattr(self, "r_mode", None) is not None else "飞铁"
        names = {"飞": "飞机", "铁": "火车/高铁"}
        parts = [names.get(ch, ch) for ch in pattern]
        if len(parts) <= 1:
            return f"多段路线：{parts[0] if parts else ''} 直达"
        return f"多段路线：{' → '.join(parts)}（{len(parts)} 段，分开购票）"

    def _build_route_tab(self) -> None:
        tab = self.route_tab
        default_date = (date_cls.today() + timedelta(days=1)).strftime("%Y-%m-%d")
        self.r_mode = tk.StringVar(value="飞铁")
        self.r_from = tk.StringVar(value="北京")
        self.r_hub1 = tk.StringVar(value="上海")
        self.r_hub2 = tk.StringVar(value="")
        self.r_to = tk.StringVar(value="杭州")
        self.r_date1 = tk.StringVar(value=default_date)
        self.r_date2 = tk.StringVar(value=default_date)
        self.r_date3 = tk.StringVar(value=default_date)
        self.r_seats = tk.StringVar(value="二等座,一等座")
        self.r_ticket_type = tk.StringVar(value="成人票")
        self.r_min_transfer = tk.StringVar(value="150")
        self.r_max_transfer = tk.StringVar(value="720")
        self.r_after = tk.StringVar(value="")
        self.r_before = tk.StringVar(value="")
        self.r_browser = tk.StringVar(value="auto")
        self.r_headless = tk.BooleanVar(value=True)
        self.r_direct_only = tk.BooleanVar(value=False)
        self.r_high_speed = tk.BooleanVar(value=False)
        self.r_same_day = tk.BooleanVar(value=True)
        self.r_strategy = tk.StringVar(value="均衡")
        self.r_max_per_leg = tk.StringVar(value="25")
        self.r_price_weight = tk.StringVar(value="1.0")
        self.r_time_weight = tk.StringVar(value="0.2")
        self.r_wait_weight = tk.StringVar(value="0.1")
        self.r_auto_open = tk.BooleanVar(value=False)
        self._route_applying_preset = False
        self.r_detail = tk.StringVar(value=ROUTE_HINT)
        self.r_status = tk.StringVar(value="选择行程模式并填写各段信息")

        cond = ttk.LabelFrame(tab, text=self._route_mode_title(), padding=10)
        cond.pack(fill="x")
        self.route_cond = cond
        self._entry_row(
            cond,
            [
                ("行程模式", self.r_mode, 12, "combo", th.MULTI_LEG_MODES),
                ("出发地", self.r_from, 9),
                ("中转地1(可多个)", self.r_hub1, 9),
                ("中转地2(三段/可多个)", self.r_hub2, 9),
                ("目的地", self.r_to, 9),
            ],
            row=0,
        )
        self._entry_row(
            cond,
            [
                ("第一程日期", self.r_date1, 12, "date"),
                ("第二程日期", self.r_date2, 12, "date"),
                ("第三程日期(三段用)", self.r_date3, 12, "date"),
            ],
            row=1,
        )
        self._entry_row(
            cond,
            [
                ("火车席别", self.r_seats, 16),
                ("火车票种", self.r_ticket_type, 8, "combo", th.TRAIN_TICKET_TYPES),
                ("最短中转(分钟)", self.r_min_transfer, 6),
                ("最长中转(分钟)", self.r_max_transfer, 6),
                ("评分策略", self.r_strategy, 9, "combo", ROUTE_STRATEGIES),
            ],
            row=2,
        )
        row3 = ttk.Frame(cond)
        row3.grid(row=3, column=0, columnspan=10, sticky="w", pady=(4, 0))
        for label, var in (
            ("价格权重", self.r_price_weight),
            ("时间权重", self.r_time_weight),
            ("等待惩罚", self.r_wait_weight),
        ):
            ttk.Label(row3, text=label).pack(side="left", padx=(0, 3))
            ttk.Entry(row3, textvariable=var, width=5).pack(side="left", padx=(0, 10))
            var.trace_add("write", self._on_route_weight_changed)
        ttk.Label(row3, text="每段最多").pack(side="left", padx=(0, 3))
        ttk.Combobox(
            row3, textvariable=self.r_max_per_leg,
            values=("1", "2", "3", "5", "10", "25", "50", "不限"),
            width=4, state="readonly",
        ).pack(side="left", padx=(0, 12))
        ttk.Checkbutton(row3, text="自动打开最优", variable=self.r_auto_open).pack(side="left", padx=(0, 12))
        ttk.Label(row3, text="浏览器:").pack(side="left", padx=(0, 4))
        ttk.Combobox(
            row3, textvariable=self.r_browser, values=("auto", "chrome", "edge"),
            width=6, state="readonly",
        ).pack(side="left", padx=(0, 10))
        ttk.Checkbutton(row3, text="无头", variable=self.r_headless).pack(side="left")
        row4 = ttk.Frame(cond)
        row4.grid(row=4, column=0, columnspan=10, sticky="w", pady=(2, 0))
        ttk.Label(row4, text="出发不早于:").pack(side="left", padx=(0, 4))
        self._build_time_picker(row4, self.r_after, 8).pack(side="left", padx=(0, 12))
        ttk.Label(row4, text="最终到达不晚于:").pack(side="left", padx=(0, 4))
        self._build_time_picker(row4, self.r_before, 8).pack(side="left", padx=(0, 16))
        self.r_direct_check = ttk.Checkbutton(row4, text="仅直飞", variable=self.r_direct_only)
        self.r_direct_check.pack(side="left", padx=(0, 14))
        self.r_highspeed_check = ttk.Checkbutton(row4, text="仅高铁/动车", variable=self.r_high_speed)
        self.r_highspeed_check.pack(side="left", padx=(0, 14))
        ttk.Checkbutton(
            row4, text="仅当天中转（不勾选则按填写的后续日期中转）", variable=self.r_same_day
        ).pack(side="left")

        for widget in cond.grid_slaves(row=0):
            if isinstance(widget, ttk.Combobox):
                widget.bind("<<ComboboxSelected>>", self._on_route_mode_change)
                break
        for widget in cond.grid_slaves(row=2):
            if (
                isinstance(widget, ttk.Combobox)
                and str(widget.cget("textvariable")) == str(self.r_strategy)
            ):
                widget.bind("<<ComboboxSelected>>", self._apply_route_strategy_preset)
                break

        btn_frame = ttk.Frame(tab)
        btn_frame.pack(fill="x", pady=(8, 0))
        self.route_query_btn = ttk.Button(
            btn_frame, text="搜索多段路线", style="Accent.TButton", command=self.query_route
        )
        self.route_query_btn.pack(side="left")
        ttk.Button(btn_frame, text="按权重重排", command=self._rescore_routes).pack(side="left", padx=8)
        ttk.Button(
            btn_frame, text="打开最优方案", command=lambda: self.open_route_pages("best")
        ).pack(side="left")
        ttk.Button(
            btn_frame, text="打开选中方案", command=lambda: self.open_route_pages("selected")
        ).pack(side="left", padx=8)
        ttk.Button(
            btn_frame, text="加入监控/自动下单", command=self.add_route_tasks
        ).pack(side="left", padx=(0, 8))
        ttk.Label(
            btn_frame, text="飞=飞机 铁=火车/高铁 · 中转地可逗号填多个", foreground="#6b7280"
        ).pack(side="left", padx=10)
        ttk.Label(btn_frame, textvariable=self.r_status).pack(side="right")

        ttk.Label(
            tab, textvariable=self.r_detail, style="Muted.TLabel",
            wraplength=1100, justify="left",
        ).pack(anchor="w", pady=(4, 4))

        cols = ["rank", "leg1", "t1", "leg2", "t2", "leg3", "t3", "seats", "wait", "total_price", "total_time", "score"]
        widths = [40, 88, 118, 88, 118, 88, 118, 150, 58, 72, 64, 56]
        self.route_tree = self._tree_with_scroll(tab, cols, widths)
        for col, title in zip(
            cols,
            ["排名", "第一程", "第一程时间", "第二程", "第二程时间", "第三程", "第三程时间",
             "席位", "中转等待", "总价(估)", "总耗时", "得分"],
        ):
            self.route_tree.heading(col, text=title, command=lambda c=col: self._sort_route(c))
        self.route_tree.bind("<Double-1>", lambda e: self.open_route_pages("selected"))
        self.route_tree.bind("<<TreeviewSelect>>", self._on_route_select)

    def _on_route_mode_change(self, event=None) -> None:
        pattern = self.r_mode.get().strip()
        if pattern not in th.MULTI_LEG_MODES:
            pattern = "飞铁"
            self.r_mode.set(pattern)
        try:
            self.route_cond.configure(text=self._route_mode_title())
            self.r_direct_check.configure(state="normal" if "飞" in pattern else "disabled")
            self.r_highspeed_check.configure(state="normal" if "铁" in pattern else "disabled")
        except Exception:
            pass
        try:
            if self.route_tree.get_children():
                self.route_results = []
                self.route_rows.clear()
                self.route_best = None
                for iid in self.route_tree.get_children():
                    self.route_tree.delete(iid)
        except Exception:
            pass
        self.r_detail.set(ROUTE_HINT)
        self.r_status.set(f"当前行程模式：{pattern}（{self._route_mode_title().split('：', 1)[-1]}）")
        self.append_log(f"多段路线模式切换为：{pattern}")

    def _on_route_weight_changed(self, *_args) -> None:
        if not getattr(self, "_route_applying_preset", False) and hasattr(self, "r_strategy"):
            self.r_strategy.set("自定义")

    def _read_route_weights(self) -> tuple[float, float, float] | None:
        try:
            return (
                float(self.r_price_weight.get().strip() or 1.0),
                float(self.r_time_weight.get().strip() or 0.2),
                float(self.r_wait_weight.get().strip() or 0.1),
            )
        except ValueError:
            messagebox.showerror("条件错误", "价格/时间/等待权重需要是数字")
            return None

    def _route_per_leg_limit(self) -> int:
        value = self.r_max_per_leg.get().strip()
        if value == "不限":
            return 9999
        try:
            return max(1, int(value))
        except ValueError:
            return 25

    def _apply_route_strategy_preset(self, event=None) -> None:
        values = COMBO_PRESETS.get(self.r_strategy.get())
        if not values:
            return
        self._route_applying_preset = True
        try:
            self.r_price_weight.set(f"{values[0]:g}")
            self.r_time_weight.set(f"{values[1]:g}")
            self.r_wait_weight.set(f"{values[2]:g}")
        finally:
            self._route_applying_preset = False
        self.append_log(f"已将评分策略设为「{self.r_strategy.get()}」")
        if self.route_results:
            self._rescore_routes()

    def _rescore_routes(self) -> None:
        """不重新联网：用当前权重对已有结果重新评分、排序。"""
        if not self.route_results:
            messagebox.showinfo("提示", "请先搜索多段路线")
            return
        weights = self._read_route_weights()
        if weights is None:
            return
        price_weight, time_weight, wait_weight = weights
        for combo in self.route_results:
            combo["score"] = round(
                combo.get("total_price", 0) * price_weight
                + combo.get("total_min", 0) * time_weight
                + combo.get("wait_min", 0) * wait_weight,
                2,
            )
        self.route_results.sort(key=lambda c: c.get("score", 0))
        self.route_sort_col = "score"
        self.route_sort_rev = False
        self.route_best = self.route_results[0]
        self._render_route_results(self.route_results, self.route_context, announce=False)
        best = self.route_best
        codes = "+".join(str(leg.get("code", "")) for leg in best.get("legs") or [])
        self.r_status.set(
            f"已按当前权重重排 {len(self.route_results)} 个方案 · 最优 {codes} · "
            f"¥{best.get('total_price', 0):.0f}"
        )
        self.append_log("已按当前权重重新评分并排序。")

    def _sort_route(self, col: str) -> None:
        if not self.route_results or col == "rank":
            return

        def leg_at(combo: dict, index: int) -> dict | None:
            legs = combo.get("legs") or []
            return legs[index] if index < len(legs) else None

        keys = {
            "leg1": lambda c: str((leg_at(c, 0) or {}).get("code", "")),
            "leg2": lambda c: str((leg_at(c, 1) or {}).get("code", "")),
            "leg3": lambda c: str((leg_at(c, 2) or {}).get("code", "")),
            "t1": lambda c: (leg_at(c, 0) or {}).get("dep", datetime.max),
            "t2": lambda c: (leg_at(c, 1) or {}).get("dep", datetime.max),
            "t3": lambda c: (leg_at(c, 2) or {}).get("dep", datetime.max),
            "seats": lambda c: "/".join(str(leg.get("seat", "")) for leg in c.get("legs") or []),
            "wait": lambda c: c.get("wait_min", 0),
            "total_price": lambda c: c.get("total_price", 0),
            "total_time": lambda c: c.get("total_min", 0),
            "score": lambda c: c.get("score", 0),
        }
        key = keys.get(col)
        if key is None:
            return
        if self.route_sort_col == col:
            self.route_sort_rev = not self.route_sort_rev
        else:
            self.route_sort_col = col
            self.route_sort_rev = False
        self.route_results.sort(key=key, reverse=self.route_sort_rev)
        self._render_route_results(self.route_results, self.route_context, announce=False)
        label = {
            "leg1": "第一程", "leg2": "第二程", "leg3": "第三程",
            "t1": "第一程时间", "t2": "第二程时间", "t3": "第三程时间",
            "seats": "席位", "wait": "中转等待", "total_price": "总价",
            "total_time": "总耗时", "score": "得分",
        }.get(col, col)
        self.r_status.set(
            f"按「{label}」{'降序' if self.route_sort_rev else '升序'} · "
            f"{len(self.route_results)} 个方案"
        )

    def _ask_route_presale_action(self, lines: list[str]) -> str:
        """返回 reference / wait / cancel，让用户选择立即参考查询还是等待开售。"""
        dialog = tk.Toplevel(self)
        dialog.title("火车段尚未开售")
        dialog.transient(self)
        dialog.resizable(False, False)
        dialog.configure(bg=BG)
        main = ttk.Frame(dialog, padding=14)
        main.pack(fill="both", expand=True)
        text = (
            "多段路线的火车段尚未开售：\n\n"
            + "\n".join(lines)
            + "\n\n立即参考查询：用当前可售日期的车次时刻作为参考，"
            "可以现在查询和规划，但不是目标日期的真实余票，开售后仍需重新查询。\n"
            "等待开售：保持程序运行，开售后自动查询完整路线；等待期间可取消。"
        )
        ttk.Label(
            main, text=text, wraplength=520, justify="left",
        ).pack(anchor="w")
        choice = tk.StringVar(value="cancel")

        def pick(value: str) -> None:
            choice.set(value)
            try:
                dialog.grab_release()
            except Exception:
                pass
            dialog.destroy()

        buttons = ttk.Frame(main)
        buttons.pack(fill="x", pady=(14, 0))
        ttk.Button(
            buttons, text="立即参考查询（现在）", style="Accent.TButton",
            command=lambda: pick("reference"),
        ).pack(side="left")
        ttk.Button(
            buttons, text="等待开售并自动查询", command=lambda: pick("wait"),
        ).pack(side="left", padx=8)
        ttk.Button(buttons, text="取消", command=lambda: pick("cancel")).pack(side="right")
        dialog.protocol("WM_DELETE_WINDOW", lambda: pick("cancel"))
        dialog.update_idletasks()
        dialog_w = max(580, dialog.winfo_reqwidth())
        x = self.winfo_rootx() + max(0, (self.winfo_width() - dialog_w) // 2)
        y = self.winfo_rooty() + max(0, (self.winfo_height() - dialog.winfo_reqheight()) // 2)
        dialog.geometry(f"+{x}+{y}")
        dialog.grab_set()
        self.wait_window(dialog)
        return choice.get()

    def _ask_reference_open_action(self, has_flight: bool) -> str:
        """参考方案打开购票页前说明火车段未开售，并给出等待/只开航班的选择。"""
        dialog = tk.Toplevel(self)
        dialog.title("参考方案无法打开火车购票页")
        dialog.transient(self)
        dialog.resizable(False, False)
        dialog.configure(bg=BG)
        main = ttk.Frame(dialog, padding=14)
        main.pack(fill="both", expand=True)
        text = (
            "当前是参考方案，火车段尚未开售。\n\n"
            "直接打开目标日期的 12306 火车购票页会看到「查询超时/无结果」，"
            "因此本工具不会打开尚未开售的火车段页面。\n\n"
            "你可以改为等待开售并自动查询，或只打开现在已经可以查询的航班段。"
        )
        ttk.Label(main, text=text, wraplength=500, justify="left").pack(anchor="w")
        choice = tk.StringVar(value="cancel")

        def pick(value: str) -> None:
            choice.set(value)
            try:
                dialog.grab_release()
            except Exception:
                pass
            dialog.destroy()

        buttons = ttk.Frame(main)
        buttons.pack(fill="x", pady=(14, 0))
        ttk.Button(
            buttons, text="等待开售并自动查询", style="Accent.TButton",
            command=lambda: pick("wait"),
        ).pack(side="left")
        if has_flight:
            ttk.Button(
                buttons, text="只打开航班段", command=lambda: pick("flight"),
            ).pack(side="left", padx=8)
        ttk.Button(buttons, text="取消", command=lambda: pick("cancel")).pack(side="right")
        dialog.protocol("WM_DELETE_WINDOW", lambda: pick("cancel"))
        dialog.update_idletasks()
        dialog_w = max(540, dialog.winfo_reqwidth())
        x = self.winfo_rootx() + max(0, (self.winfo_width() - dialog_w) // 2)
        y = self.winfo_rooty() + max(0, (self.winfo_height() - dialog.winfo_reqheight()) // 2)
        dialog.geometry(f"+{x}+{y}")
        dialog.grab_set()
        self.wait_window(dialog)
        return choice.get()

    def _cancel_route_wait(self) -> None:
        self.route_wait_token += 1
        try:
            self.route_wait_stop.set()
        except Exception:
            pass
        self.route_wait_thread = None
        self._stop_activity()
        try:
            self.route_query_btn.configure(state="normal", text="搜索多段路线")
        except Exception:
            pass
        self.r_status.set("已取消等待火车段开售")
        self.append_log("多段路线：已取消等待火车段开售")

    def _route_wait_ready(self, token: int) -> None:
        if token != self.route_wait_token:
            return
        self.route_wait_thread = None
        self._stop_activity()
        self.route_query_btn.configure(state="normal", text="搜索多段路线")
        self.append_log("多段路线：火车段已开售，开始自动查询")
        self.query_route()

    def _route_wait_failed(self, token: int, message: str) -> None:
        if token != self.route_wait_token:
            return
        self.route_wait_thread = None
        self._stop_activity()
        self.route_query_btn.configure(state="normal", text="搜索多段路线")
        self.r_status.set("等待开售失败")
        self.append_log(f"多段路线等待火车段开售失败: {message}")
        messagebox.showerror("等待开售失败", message, parent=self)

    def _start_route_presale_wait(
        self, blockers: list[dict], check_legs: list[tuple[str, str, str]], purpose_codes: str,
    ) -> None:
        if self.route_wait_thread is not None and self.route_wait_thread.is_alive():
            return
        self.route_wait_token += 1
        token = self.route_wait_token
        stop = threading.Event()
        self.route_wait_stop = stop
        self.route_query_btn.configure(state="normal", text="取消等待开售")
        self.r_status.set("等待火车段开售…")
        self.append_log("多段路线：开始等待火车段开售，开售后自动查询（可取消）")
        self._start_activity()
        proxy_dates = [
            (date_cls.today() + timedelta(days=1)).strftime("%Y-%m-%d"),
            date_cls.today().strftime("%Y-%m-%d"),
        ]

        def worker() -> None:
            try:
                client = th.Train12306(stations_file=str(STATIONS_FILE))
                # 用一个已开售的日期探测同一区间的起售时间；查不到则退回预计开售日。
                hints: dict[tuple[str, str, str], str] = {}
                for start_city, end_city, date_s in check_legs:
                    if stop.is_set():
                        return
                    hhmm = ""
                    for proxy_date in proxy_dates:
                        try:
                            fc = client.station_code(start_city)
                            tc = client.station_code(end_city)
                            proxy_trains = client.query(
                                proxy_date, fc, tc, purpose_codes=purpose_codes
                            )
                            hhmm = th.infer_station_sale_hhmm(proxy_trains)
                        except Exception:
                            hhmm = ""
                        if hhmm:
                            break
                    hints[(start_city, end_city, date_s)] = hhmm

                wait_until = 0.0
                for start_city, end_city, date_s in check_legs:
                    hhmm = hints.get((start_city, end_city, date_s), "")
                    try:
                        info = th.train_presale_info(date_s, sale_time=hhmm or "")
                        sale_dt = info.get("sale_datetime")
                        if sale_dt is not None:
                            wait_until = max(wait_until, sale_dt.timestamp())
                    except Exception:
                        pass
                if wait_until <= 0:
                    for blocker in blockers:
                        sale_dt = blocker.get("sale_datetime")
                        if sale_dt is not None:
                            wait_until = max(wait_until, sale_dt.timestamp())
                if wait_until <= 0:
                    wait_until = time.time()
                estimated = datetime.fromtimestamp(wait_until).strftime("%Y-%m-%d %H:%M")
                if wait_until > time.time():
                    self.post(
                        self.append_log,
                        f"多段路线：预计火车段约 {estimated} 开售，等待中；"
                        "再次点击「取消等待开售」可中止",
                    )
                while not stop.is_set():
                    remaining = wait_until - time.time()
                    if remaining <= 0:
                        break
                    stop.wait(min(remaining, 60.0))
                if stop.is_set():
                    return

                last_log = 0.0
                while not stop.is_set():
                    if time.time() > wait_until + 24 * 3600:
                        self.post(
                            self._route_wait_failed, token,
                            "等待火车段开售超过 24 小时，已停止重试；请稍后手动搜索",
                        )
                        return
                    try:
                        for start_city, end_city, date_s in check_legs:
                            fc = client.station_code(start_city)
                            tc = client.station_code(end_city)
                            client.query(date_s, fc, tc, purpose_codes=purpose_codes)
                        if stop.is_set():
                            return
                        self.post(self._route_wait_ready, token)
                        return
                    except Exception as exc:
                        now = time.time()
                        if now - last_log >= 300:
                            last_log = now
                            self.post(
                                self.append_log,
                                f"多段路线：火车段尚未就绪，继续等待开售: {exc}",
                            )
                    elapsed = time.time() - wait_until
                    delay = 30.0 if elapsed < 600 else (300.0 if elapsed < 3600 else 900.0)
                    stop.wait(delay)
            except Exception as exc:
                if not stop.is_set():
                    self.post(self._route_wait_failed, token, str(exc))

        self.route_wait_thread = threading.Thread(target=worker, daemon=True)
        self.route_wait_thread.start()

    def query_route(self, wait_for_presale: bool = False) -> None:
        if self.route_wait_thread is not None and self.route_wait_thread.is_alive():
            self._cancel_route_wait()
            return
        if self.route_query_thread and self.route_query_thread.is_alive():
            return
        pattern = self.r_mode.get().strip()
        if pattern not in th.MULTI_LEG_MODES:
            messagebox.showerror("条件错误", "请选择有效的行程模式")
            return
        leg_types = ["flight" if ch == "飞" else "train" for ch in pattern]
        leg_count = len(leg_types)
        from_city = self.r_from.get().strip()
        hub1_cities = list(dict.fromkeys(th.split_csv(self.r_hub1.get())))
        hub2_cities = list(dict.fromkeys(th.split_csv(self.r_hub2.get())))
        to_city = self.r_to.get().strip()
        if not from_city or not to_city:
            messagebox.showerror("条件错误", "请填写出发地和目的地")
            return
        if leg_count >= 2 and not hub1_cities:
            messagebox.showerror("条件错误", "两段及以上行程需要填写中转地1（可用逗号填多个候选）")
            return
        if leg_count >= 3 and not hub2_cities:
            messagebox.showerror("条件错误", "三段行程需要填写中转地2（可用逗号填多个候选）")
            return
        if leg_count == 1:
            variants = [[from_city, to_city]]
        elif leg_count == 2:
            variants = [[from_city, hub, to_city] for hub in hub1_cities]
        else:
            variants = [
                [from_city, hub1, hub2, to_city]
                for hub1 in hub1_cities
                for hub2 in hub2_cities
            ]
        if len(variants) > 12:
            messagebox.showerror(
                "条件错误",
                f"中转候选组合有 {len(variants)} 个，最多 12 个；请减少候选数量",
            )
            return
        dates = [self.r_date1.get().strip(), self.r_date2.get().strip(), self.r_date3.get().strip()][:leg_count]
        for idx, date_s in enumerate(dates):
            if not self._valid_date(date_s):
                messagebox.showerror("日期错误", f"第 {idx + 1} 程日期格式应为 YYYY-MM-DD")
                return
        for idx in range(1, leg_count):
            if dates[idx] < dates[idx - 1]:
                messagebox.showerror("日期错误", f"第 {idx + 1} 程日期不能早于前一程", parent=self)
                return
        reference_mode = False
        reference_blocked_dates: set[str] = set()
        blockers = th.route_train_presale_blockers(leg_types, dates)
        if blockers:
            lines = []
            for blocker in blockers:
                sale_text = blocker.get("sale_date") or "待定"
                lines.append(
                    f"第 {blocker['leg']} 程火车（{blocker['date']}）预计 {sale_text} 开售"
                )
            action = "wait" if wait_for_presale else self._ask_route_presale_action(lines)
            if action == "cancel":
                self.r_status.set("火车段尚未开售")
                self.append_log("多段路线：火车段尚未开售，未继续查询")
                return
            if action == "wait":
                blocked_indexes = {int(b["leg"]) - 1 for b in blockers}
                check_legs: list[tuple[str, str, str]] = []
                seen_check: set[tuple[str, str, str]] = set()
                for variant in variants:
                    for idx in sorted(blocked_indexes):
                        if leg_types[idx] != "train":
                            continue
                        key = (variant[idx], variant[idx + 1], dates[idx])
                        if key not in seen_check:
                            seen_check.add(key)
                            check_legs.append(key)
                purpose_codes = th.TICKET_PURPOSE_CODES.get(self.r_ticket_type.get(), "ADULT")
                self._start_route_presale_wait(blockers, check_legs, purpose_codes)
                return
            reference_mode = True
            reference_blocked_dates = {str(b["date"]) for b in blockers}
            self.append_log(
                "多段路线：火车段尚未开售，立即使用当前可售日期的参考班次查询"
                "（参考规划，不是目标日期真实余票）"
            )
        today = date_cls.today()
        checked_train_dates: set[str] = set()
        for idx, leg_type in enumerate(leg_types):
            day = datetime.strptime(dates[idx], "%Y-%m-%d").date()
            if leg_type == "train":
                if dates[idx] not in checked_train_dates:
                    checked_train_dates.add(dates[idx])
                    if dates[idx] in reference_blocked_dates:
                        continue
                    if not self._check_train_date(dates[idx]):
                        return
            elif day < today:
                messagebox.showerror("日期错误", f"第 {idx + 1} 程（航班）日期不能早于今天。", parent=self)
                return
        seats = th.split_csv(self.r_seats.get()) or ["二等座"]
        ticket_type = self.r_ticket_type.get()
        purpose = th.TICKET_PURPOSE_CODES.get(ticket_type, "ADULT")
        try:
            min_transfer = int(self.r_min_transfer.get().strip() or 150)
            max_transfer = int(self.r_max_transfer.get().strip() or 720)
        except ValueError:
            messagebox.showerror("条件错误", "中转分钟数需要是数字")
            return
        if min_transfer < 0 or max_transfer < min_transfer:
            messagebox.showerror("条件错误", "中转时间范围不正确（最短不能大于最长）")
            return
        weights = self._read_route_weights()
        if weights is None:
            return
        price_weight, time_weight, wait_weight = weights
        max_per_leg = self._route_per_leg_limit()
        first_after = self.r_after.get().strip()
        final_before = self.r_before.get().strip()
        direct_only = bool(self.r_direct_only.get())
        high_speed = bool(self.r_high_speed.get())
        same_day = bool(self.r_same_day.get())
        browser = self.r_browser.get()
        headless = self.r_headless.get()
        if self.route_results:
            self.route_results = []
            self.route_rows.clear()
            self.route_best = None
            for iid in self.route_tree.get_children():
                self.route_tree.delete(iid)
        self.route_sort_col = "score"
        self.route_sort_rev = False
        self._start_activity()
        self.route_query_btn.configure(state="disabled", text="正在搜索组合")
        extra = "，含航班需启动浏览器" if "飞" in pattern else ""
        reference_prefix = "参考查询（火车段未开售）· " if reference_mode else ""
        if len(variants) > 1:
            self.r_status.set(
                f"{reference_prefix}查询中（{leg_count} 段，{len(variants)} 个中转候选组合{extra}，可能较慢）…"
            )
        else:
            self.r_status.set(f"{reference_prefix}查询中（{leg_count} 段{extra}）…")

        def worker():
            fclient = None
            try:
                if "飞" in pattern:
                    fclient = th.FlightClient(headless=headless, browser=browser)
                tclient = None
                if "铁" in pattern:
                    tclient = th.Train12306(stations_file=str(STATIONS_FILE))
                all_combos: list[dict] = []
                errors: list[str] = []
                seen_errors: set[str] = set()
                leg_cache: dict[tuple, list[dict]] = {}
                cache_errors: dict[tuple, str] = {}
                sale_time_hints: dict[str, str] = {}
                reference_proxy_dates = [
                    (date_cls.today() + timedelta(days=offset)).strftime("%Y-%m-%d")
                    for offset in (1, 2, 3, 0)
                ]

                def get_leg_options(idx, start_city, end_city, date_s, leg_type):
                    key = (leg_type, start_city, end_city, date_s)
                    if key in leg_cache:
                        return leg_cache[key]
                    if key in cache_errors:
                        raise RuntimeError(cache_errors[key])
                    try:
                        if leg_type == "flight":
                            fc = th.ctrip_city_code(start_city)
                            tc = th.ctrip_city_code(end_city)
                            flights = fclient.query(fc, tc, date_s)
                            options = th.build_flight_leg_options(
                                flights, fc, tc, date_s, direct_only=direct_only
                            )
                            kind_text = "航班"
                        else:
                            fc = tclient.station_code(start_city)
                            tc = tclient.station_code(end_city)
                            reference_leg = (
                                reference_mode and date_s in reference_blocked_dates
                            )
                            query_dates = reference_proxy_dates if reference_leg else [date_s]
                            trains = []
                            for query_date in query_dates:
                                try:
                                    trains = tclient.query(
                                        query_date, fc, tc, purpose_codes=purpose
                                    )
                                except Exception:
                                    if not reference_leg:
                                        raise
                                    trains = []
                                if trains or not reference_leg:
                                    break
                            for train in trains:
                                hhmm = th.sale_time_hhmm(train.sale_time)
                                if hhmm:
                                    sale_time_hints[f"{train.code}|{date_s}"] = hhmm
                            if reference_leg:
                                for train in trains:
                                    train.query_date = date_s
                                kind_text = "参考火车票（未开售）"
                            else:
                                kind_text = "火车票"
                            options = th.build_train_leg_options(
                                trains, seats, ticket_type=ticket_type, high_speed_only=high_speed
                            )
                    except Exception as exc:
                        msg = f"第 {idx + 1} 程（{start_city}→{end_city}）查询失败：{exc}"
                        cache_errors[key] = msg
                        raise RuntimeError(msg) from exc
                    if not options:
                        msg = (
                            f"第 {idx + 1} 程（{start_city}→{end_city}，{date_s}）"
                            f"没有查到可购的{kind_text}"
                        )
                        cache_errors[key] = msg
                        raise RuntimeError(msg)
                    leg_cache[key] = options
                    return options

                for variant in variants:
                    try:
                        leg_options: list[list[dict]] = []
                        for idx, leg_type in enumerate(leg_types):
                            leg_options.append(
                                get_leg_options(
                                    idx, variant[idx], variant[idx + 1], dates[idx], leg_type
                                )
                            )
                        combos = th.find_multi_leg_trips(
                            leg_options,
                            min_transfer=min_transfer, max_transfer=max_transfer,
                            price_weight=price_weight, time_weight=time_weight,
                            wait_weight=wait_weight,
                            first_after=first_after, final_before=final_before,
                            same_day_only=same_day, limit=300, max_per_leg=max_per_leg,
                            mode=pattern,
                            meta={
                                "from_city": from_city, "to_city": to_city,
                                "hubs": variant[1:-1], "pattern": pattern,
                            },
                        )
                        all_combos.extend(combos)
                    except Exception as exc:
                        msg = str(exc)
                        if msg not in seen_errors:
                            seen_errors.add(msg)
                            errors.append(msg)
                if not all_combos and errors:
                    raise RuntimeError("；".join(errors[:4]))
                if errors and all_combos:
                    self.post(
                        self.append_log,
                        "多段路线：部分中转候选查询失败（已跳过）：" + "；".join(errors[:3]),
                    )
                all_combos.sort(key=lambda item: item.get("score", 0))
                final_combos = all_combos[:300]
                context = {
                    "pattern": pattern, "variants": len(variants),
                    "weight": (price_weight, time_weight, wait_weight),
                    "max_per_leg": max_per_leg,
                    "reference": reference_mode,
                    "reference_blocked_dates": sorted(reference_blocked_dates),
                    "sale_time_hints": dict(sale_time_hints),
                }
                self.post(self._render_route_results, final_combos, context, True)
            except Exception as exc:
                self.post(self._route_failed, str(exc))
            finally:
                self.post(lambda: self.route_query_btn.configure(state="normal", text="搜索多段路线"))
                self.post(self._stop_activity)
                if fclient is not None:
                    fclient.close()

        self.route_query_thread = threading.Thread(target=worker, daemon=True)
        self.route_query_thread.start()

    def _render_route_results(self, combos: list[dict], context: dict, announce: bool = True) -> None:
        self.route_results = combos
        self.route_context = context
        self.route_rows.clear()
        for iid in self.route_tree.get_children():
            self.route_tree.delete(iid)
        if not combos:
            self.route_best = None
            self.r_detail.set(ROUTE_HINT)
            if announce:
                prefix = (
                    "参考查询（火车段未开售，使用当前可售日期班次）："
                    if context.get("reference") else ""
                )
                self.r_status.set(
                    prefix + "没有满足条件的方案，尝试放宽中转时间或调整后续日期"
                )
                self.append_log(prefix + "多段路线搜索：没有满足条件的方案")
            return
        for idx, combo in enumerate(combos):
            legs = combo.get("legs") or []
            def leg_text(i: int) -> str:
                if i >= len(legs):
                    return ""
                leg = legs[i]
                return f"{'机' if leg.get('leg_type') == 'flight' else '车'} {leg.get('code', '')}"
            def leg_time(i: int) -> str:
                if i >= len(legs):
                    return ""
                leg = legs[i]
                return f"{leg['dep']:%m-%d %H:%M}→{leg['arr']:%H:%M}"
            seats_text = "/".join(str(leg.get("seat", "")) for leg in legs)
            iid = self.route_tree.insert(
                "", "end",
                values=[
                    idx + 1,
                    leg_text(0), leg_time(0),
                    leg_text(1), leg_time(1),
                    leg_text(2), leg_time(2),
                    seats_text,
                    f"{combo.get('wait_min', 0):.0f}分",
                    f"¥{combo.get('total_price', 0):.0f}",
                    f"{int(round(combo.get('total_min', 0)))}分",
                    f"{combo.get('score', 0):.0f}",
                ],
                tags=("odd" if idx % 2 else "even",),
            )
            self.route_rows[iid] = combo
        first = self.route_tree.get_children()[0]
        self.route_tree.selection_set(first)
        self.route_tree.focus(first)
        self._update_route_detail(combos[0])
        if not announce:
            return
        self.route_best = combos[0]
        best = combos[0]
        codes = "+".join(str(leg.get("code", "")) for leg in best.get("legs") or [])
        reference = bool(context.get("reference"))
        prefix = "参考方案（火车段未开售）· " if reference else ""
        self.r_status.set(
            f"{prefix}{len(combos)} 个方案 · 最优 {codes} · ¥{best.get('total_price', 0):.0f} · "
            f"{int(round(best.get('total_min', 0)))}分"
        )
        self.append_log(
            f"{prefix}最优多段方案（{best.get('mode', '')}）：{codes}，"
            f"总价约 ¥{best.get('total_price', 0):.0f}"
        )
        if reference:
            blocked = ",".join(context.get("reference_blocked_dates") or [])
            self.append_log(
                "注意：以上火车段使用当前可售日期的参考车次时刻，不是目标日期的真实余票"
                + (f"（未开售日期: {blocked}）" if blocked else "")
                + "；开售后请重新搜索或使用等待开售功能。"
            )
        if self.r_auto_open.get() and not reference:
            self._open_route_pages(best)
        elif self.r_auto_open.get() and reference:
            self.append_log("参考方案不会自动打开购票页，请开售后重新查询后再打开。")

    def _on_route_select(self, event=None) -> None:
        selection = self.route_tree.selection()
        if selection:
            combo = self.route_rows.get(selection[0])
            if combo:
                self._update_route_detail(combo)

    def _update_route_detail(self, combo: dict) -> None:
        if not combo:
            self.r_detail.set(ROUTE_HINT)
            return
        legs = combo.get("legs") or []
        parts = []
        for leg in legs:
            prefix = "机" if leg.get("leg_type") == "flight" else "车"
            parts.append(
                f"{prefix} {leg.get('code', '')} {leg.get('from', '')}→{leg.get('to', '')} "
                f"¥{leg.get('price', 0):g}"
            )
        waits = []
        for i in range(1, len(legs)):
            wait = (legs[i]["dep"] - legs[i - 1]["arr"]).total_seconds() / 60.0
            waits.append(f"{wait:.0f}分")
        total_min = int(round(combo.get("total_min", 0)))
        hours, minutes = divmod(max(0, total_min), 60)
        text = "选中方案：" + " + ".join(parts)
        if self.route_context.get("reference"):
            text = "参考方案（火车段未开售，使用当前可售日期参考车次）｜" + text
        text += f" = ¥{combo.get('total_price', 0):g}"
        if waits:
            text += " ｜ 中转等待 " + " + ".join(waits)
        text += f" ｜ 总耗时 {hours}小时{minutes:02d}分 ｜ 得分 {combo.get('score', 0):.0f}"
        self.r_detail.set(text)

    def open_route_pages(self, which: str) -> None:
        if not self.route_results:
            messagebox.showinfo("提示", "请先搜索多段路线")
            return
        if which == "best":
            combo = self.route_best or self.route_results[0]
        else:
            selection = self.route_tree.selection()
            if not selection:
                messagebox.showinfo("提示", "请先在列表中选择一个方案")
                return
            combo = self.route_rows.get(selection[0])
            if not combo:
                return
        self._open_route_pages(combo)

    def _open_route_pages(self, combo: dict, only_flights: bool = False) -> None:
        try:
            legs = combo.get("legs") or []
            reference = bool(self.route_context.get("reference"))
            if reference and not only_flights:
                has_flight = any(leg.get("leg_type") == "flight" for leg in legs)
                action = self._ask_reference_open_action(has_flight)
                if action == "wait":
                    self.query_route(wait_for_presale=True)
                elif action == "flight":
                    self._open_route_pages(combo, only_flights=True)
                return
            if reference:
                self.append_log("参考方案：只打开航班段；火车段尚未开售，已跳过。")
            opened = 0
            opened_train = False
            for leg in legs:
                if only_flights and leg.get("leg_type") != "flight":
                    continue
                date_s = leg.get("date") or leg["dep"].strftime("%Y-%m-%d")
                if leg.get("leg_type") == "flight":
                    url = (
                        f"https://flights.ctrip.com/online/list/oneway-"
                        f"{leg.get('from_code', '')}-{leg.get('to_code', '')}?depdate={date_s}"
                    )
                else:
                    opened_train = True
                    url = (
                        "https://kyfw.12306.cn/otn/leftTicket/init?linktypeid=dc"
                        f"&fs={quote(leg.get('from', ''))},{leg.get('from_telecode', '')}"
                        f"&ts={quote(leg.get('to', ''))},{leg.get('to_telecode', '')}"
                        f"&date={date_s}&flag=N,N,Y"
                    )
                webbrowser.open(url)
                opened += 1
            self.append_log(f"已打开 {opened} 段购票页：多段方案 {combo.get('mode', '')}")
            if opened_train and self.r_ticket_type.get() != "成人票":
                self.append_log("提示：12306 购票页需手动切换到对应票种（如学生票），并确认乘车人符合该票种条件。")
        except Exception as exc:
            self.append_log(f"打开购票页失败: {exc}")

    def _auto_book_ready_reason(self) -> str:
        if not self.book_logged_in:
            return "请先到「下单」页扫码登录 12306，或导入 Cookie 文件。"
        if self._manual_passenger_mode():
            if not (self.b_passenger.get().strip() and self.b_idno.get().strip()):
                return "手动乘客需要同时填写姓名和证件号，或改用「选择乘车人/偏好…」多选乘车人。"
        elif not self._selected_passengers:
            return "请先到「下单」页点「读取乘车人」，并在「选择乘车人/偏好…」中至少选择 1 位乘车人。"
        return ""

    def _ask_route_monitor_action(
        self, train_legs: list[dict], flight_count: int, auto_ready_reason: str,
    ) -> str:
        """返回 monitor / book / cancel，决定是否把多段路线火车段接入监控并自动下单。"""
        dialog = tk.Toplevel(self)
        dialog.title("多段路线加入监控")
        dialog.transient(self)
        dialog.resizable(False, False)
        dialog.configure(bg=BG)
        main = ttk.Frame(dialog, padding=14)
        main.pack(fill="both", expand=True)
        leg_lines = []
        for leg in train_legs:
            date_s = leg.get("date") or leg["dep"].strftime("%Y-%m-%d")
            leg_lines.append(
                f"  {leg.get('code', '')} {leg.get('from', '')}→{leg.get('to', '')} "
                f"{date_s} {leg.get('dep', '')} {leg.get('seat', '')}"
            )
        text = (
            "将把以下火车段作为独立任务加入监控：\n"
            + "\n".join(leg_lines)
            + "\n\n"
        )
        if flight_count:
            text += (
                f"该方案还包含 {flight_count} 个航班段；航班暂不支持自动下单，"
                "需要在携程手动购买。\n\n"
            )
        text += (
            "日期尚未开售的火车段会启用预售等待，并尽量使用已识别的起售时间。\n"
            "自动下单会使用「下单」页当前选好的乘车人/偏好；每个火车段分别提交订单，"
            "多个火车段可能只成功一部分。\n"
            "开始监控后，命中可购票会按任务逐个尝试自动下单；成功后需在 30 分钟内支付，"
            "多个火车段会有多个订单，请分别核对。"
        )
        if auto_ready_reason:
            text += f"\n\n自动下单当前不可用：{auto_ready_reason}"
        ttk.Label(main, text=text, wraplength=570, justify="left").pack(anchor="w")
        choice = tk.StringVar(value="cancel")

        def pick(value: str) -> None:
            choice.set(value)
            try:
                dialog.grab_release()
            except Exception:
                pass
            dialog.destroy()

        buttons = ttk.Frame(main)
        buttons.pack(fill="x", pady=(14, 0))
        ttk.Button(
            buttons, text="仅监控并开始", command=lambda: pick("monitor"),
        ).pack(side="left")
        ttk.Button(
            buttons, text="自动下单并开始", style="Accent.TButton",
            command=lambda: pick("book"),
        ).pack(side="left", padx=8)
        ttk.Button(buttons, text="取消", command=lambda: pick("cancel")).pack(side="right")
        dialog.protocol("WM_DELETE_WINDOW", lambda: pick("cancel"))
        dialog.update_idletasks()
        dialog_w = max(640, dialog.winfo_reqwidth())
        x = self.winfo_rootx() + max(0, (self.winfo_width() - dialog_w) // 2)
        y = self.winfo_rooty() + max(0, (self.winfo_height() - dialog.winfo_reqheight()) // 2)
        dialog.geometry(f"+{x}+{y}")
        dialog.grab_set()
        self.wait_window(dialog)
        return choice.get()

    def _activate_monitor_for_new_tasks(self) -> None:
        """新任务加入后自动开始/重启监控，避免用户还要手动点开始。"""
        if self._closing:
            return
        try:
            self.notebook.select(self.monitor_tab)
        except Exception:
            pass
        if self.monitor_thread and self.monitor_thread.is_alive():
            if messagebox.askyesno(
                "监控运行中",
                "新任务已加入，但当前监控仍使用旧任务列表。\n\n"
                "是否立即停止当前监控并重新开始，让新任务生效？",
                parent=self,
            ):
                self.append_log("新任务已加入，正在重启监控以启用新任务")
                self.stop_monitor()
                self.after(300, self._restart_monitor_after_stop)
            else:
                self.append_log("新任务已加入；请稍后手动停止并重新开始监控")
        else:
            self.start_monitor()

    def _restart_monitor_after_stop(self) -> None:
        if self._closing:
            return
        if self.monitor_thread and self.monitor_thread.is_alive():
            self.after(300, self._restart_monitor_after_stop)
            return
        try:
            self.notebook.select(self.monitor_tab)
        except Exception:
            pass
        self.start_monitor()

    def add_route_tasks(self) -> None:
        """把多段路线选中的火车段加入监控，并可自动下单；航班段需手动购买。"""
        selection = self.route_tree.selection()
        combo = None
        if selection and selection[0] in self.route_rows:
            combo = self.route_rows[selection[0]]
        elif self.route_best is not None:
            combo = self.route_best
        if not combo:
            messagebox.showinfo("提示", "请先搜索多段路线，并选中一个方案。", parent=self)
            return
        if self.route_query_thread and self.route_query_thread.is_alive():
            messagebox.showinfo("提示", "路线仍在搜索中，请搜索完成后再加入监控。", parent=self)
            return
        legs = combo.get("legs") or []
        train_legs = [leg for leg in legs if leg.get("leg_type") == "train"]
        if not train_legs:
            messagebox.showinfo(
                "仅航班方案",
                "该方案没有火车段，无法加入火车监控/自动下单；请到携程手动购买航班。",
                parent=self,
            )
            return
        flight_count = sum(1 for leg in legs if leg.get("leg_type") == "flight")
        reason = self._auto_book_ready_reason()
        action = self._ask_route_monitor_action(train_legs, flight_count, reason)
        if action == "cancel":
            return
        auto_book = action == "book"
        if auto_book and reason:
            messagebox.showwarning("自动下单条件未满足", reason, parent=self)
            try:
                self.notebook.select(self.book_tab)
            except Exception:
                pass
            return

        context = dict(self.route_context or {})
        hints = context.get("sale_time_hints") or {}
        reference_blocked = {str(d) for d in (context.get("reference_blocked_dates") or [])}
        ticket_type = self.r_ticket_type.get()
        tasks = self.config_data.setdefault("tasks", [])
        existing_names = {str(task.get("name", "")) for task in tasks}
        added: list[str] = []
        for leg in train_legs:
            date_s = leg.get("date") or leg["dep"].strftime("%Y-%m-%d")
            code = str(leg.get("code", ""))
            from_s = str(leg.get("from", ""))
            to_s = str(leg.get("to", ""))
            seat = str(leg.get("seat", ""))
            hhmm = str(hints.get(f"{code}|{date_s}", "") or "")
            try:
                info = th.train_presale_info(date_s, sale_time=hhmm or "")
                presale_wait = not bool(info.get("on_sale"))
            except Exception:
                presale_wait = False
            if date_s in reference_blocked:
                presale_wait = True
            sale_time = hhmm if presale_wait else ""
            suffix = " 自动下单" if auto_book else ""
            name = f"多段联动 {from_s}→{to_s} {date_s} {code} {seat}{suffix}"
            if name in existing_names:
                continue
            task = {
                "type": "train",
                "name": name,
                "date": date_s,
                "from": from_s,
                "to": to_s,
                "seats": [seat] if seat else [],
                "ticket_type": ticket_type,
                "train_kind": "全部",
                "presale_wait": presale_wait,
                "sale_time": sale_time,
                "sale_advance": 0,
                "auto_book": auto_book,
                "trains": [code] if code else [],
                "depart_after": "",
                "depart_before": "",
                "allow_waitlist": True,
                "min_count": 1,
                "enabled": True,
                "interval": 5,
                "sale_burst": True,
                "auto_open": False,
                "continue_after_book": auto_book,
            }
            tasks.append(task)
            existing_names.add(name)
            added.append(name)
            if presale_wait and not sale_time:
                self.append_log(
                    f"[路线联动] 未识别 {code} 的起售时间，将按开售日 00:00 等待；"
                    "请留意车站实际起售时间。"
                )
        if not added:
            messagebox.showinfo(
                "提示", "这些火车段任务已经存在，未重复添加。", parent=self,
            )
            return
        self.save_config()
        self.refresh_tasks()
        self.append_log(
            f"[路线联动] 已加入 {len(added)} 个火车段任务"
            f"（{'命中自动下单' if auto_book else '仅监控'}），"
            "航班段需手动购买，多个火车段分别提交订单。"
        )
        try:
            self.notebook.select(self.monitor_tab)
        except Exception:
            pass
        self._activate_monitor_for_new_tasks()

    def _route_failed(self, message: str) -> None:
        self.r_status.set("搜索失败")
        self.append_log(f"多段路线搜索失败: {message}")
        messagebox.showerror("搜索失败", message)

    # ------------------------------------------------------------------
    # 监控页
    # ------------------------------------------------------------------
    def _build_monitor_tab(self) -> None:
        tab = self.monitor_tab
        top = ttk.Frame(tab)
        top.pack(fill="x")
        self.monitor_start_btn = ttk.Button(
            top, text="▶ 开始监控", style="Accent.TButton", command=self.start_monitor
        )
        self.monitor_start_btn.pack(side="left")
        self.monitor_stop_btn = ttk.Button(
            top, text="■ 停止", style="Danger.TButton", command=self.stop_monitor, state="disabled"
        )
        self.monitor_stop_btn.pack(side="left", padx=8)
        ttk.Label(
            top, text="任务在「火车/高铁」「机票」页加入；双击任务可回填条件修改。",
            foreground="#6b7280",
        ).pack(side="left", padx=16)
        self.cart_stop_after_book = tk.BooleanVar(value=True)
        ttk.Checkbutton(
            top, text="自动下单成功后停止其它候选", variable=self.cart_stop_after_book
        ).pack(side="left", padx=(16, 0))
        self.monitor_status = tk.StringVar(value="未开始")
        ttk.Label(top, textvariable=self.monitor_status).pack(side="right")

        actions = ttk.Frame(tab)
        actions.pack(fill="x", pady=(6, 0))
        ttk.Button(
            actions, text="上移", command=lambda: self.move_selected_task(-1)
        ).pack(side="left")
        ttk.Button(
            actions, text="下移", command=lambda: self.move_selected_task(1)
        ).pack(side="left", padx=(6, 0))
        ttk.Button(actions, text="启用/停用", command=self.toggle_selected_task).pack(side="left", padx=(12, 0))
        ttk.Button(actions, text="载入选中条件", command=self.load_selected_task).pack(side="left", padx=(6, 0))
        ttk.Button(actions, text="删除选中任务", command=self.delete_selected_task).pack(side="left", padx=(6, 0))
        ttk.Button(actions, text="一键提速", command=self.speed_up_tasks).pack(side="left", padx=(6, 0))
        ttk.Label(
            actions,
            text="列表顺序即检查/预抢顺序；运行中调整需重新开始监控生效",
            foreground="#6b7280",
        ).pack(side="left", padx=16)

        cols = ["type", "name", "date", "route", "cond", "interval", "status"]
        widths = [64, 210, 96, 130, 320, 70, 150]
        self.monitor_tree = self._tree_with_scroll(tab, cols, widths)
        for col, title in zip(cols, ["类型", "任务名称", "日期", "区间", "条件", "间隔(秒)", "状态"]):
            self.monitor_tree.heading(col, text=title)
        self.monitor_tree.bind("<Double-1>", self.load_selected_task)

    def refresh_tasks(self) -> None:
        if not hasattr(self, "monitor_tree"):
            return
        for iid in self.monitor_tree.get_children():
            self.monitor_tree.delete(iid)
        self.task_rows.clear()
        for idx, task in enumerate(self.config_data.get("tasks") or []):
            ttype = task.get("type", "train")
            if ttype == "train":
                cond = "席别:" + ",".join(task.get("seats") or []) + (
                    f" 车次:{','.join(task.get('trains') or [])}" if task.get("trains") else ""
                )
                if task.get("presale_wait"):
                    cond += " 预售"
                    if task.get("sale_time"):
                        cond += f" 开售:{task.get('sale_time')}"
                        try:
                            adv = int(task.get("sale_advance") or 0)
                        except Exception:
                            adv = 0
                        if adv:
                            cond += f" 提前{adv}s"
                if task.get("auto_book"):
                    cond += " 自动下单"
                train_kind = task.get("train_kind") or "全部"
                if train_kind != "全部":
                    cond += f" {train_kind}"
                route = f"{task.get('from', '')}→{task.get('to', '')}"
            else:
                cond = f"目标价:{task.get('target_price', 0)}元 跌幅:{task.get('drop_percent', 0)}%"
                if task.get("direct_only"):
                    cond += " 直飞"
                f_after = task.get("depart_after") or ""
                f_before = task.get("depart_before") or ""
                if f_after or f_before:
                    cond += f" 时段:{f_after or '00:00'}-{f_before or '23:59'}"
                route = f"{task.get('from', '')}→{task.get('to', '')}"
            task_name = str(task.get("name", ""))
            enabled = bool(task.get("enabled", True))
            status_text = "已停用" if not enabled else self.task_status.get(task_name, "等待检查")
            iid = self.monitor_tree.insert(
                "", "end",
                values=[
                    "火车票" if ttype == "train" else "机票",
                    task_name, task.get("date", ""), route, cond,
                    task.get("interval", ""), status_text,
                ],
                tags=("odd" if idx % 2 else "even",),
            )
            self.task_rows[iid] = idx

    def _set_task_status(self, name: str, text: str) -> None:
        self.task_status[name] = text
        for iid in self.monitor_tree.get_children():
            values = self.monitor_tree.item(iid, "values")
            if values and len(values) > 1 and str(values[1]) == name:
                self.monitor_tree.set(iid, "status", text)
                break

    def delete_selected_task(self) -> None:
        selection = self.monitor_tree.selection()
        if not selection:
            messagebox.showinfo("提示", "请先在列表中选择一个任务")
            return
        indices = sorted((self.task_rows[iid] for iid in selection if iid in self.task_rows), reverse=True)
        tasks = self.config_data.get("tasks") or []
        for idx in indices:
            if 0 <= idx < len(tasks):
                removed = tasks.pop(idx)
                self._monitor_enabled.pop(str(removed.get("name", "")), None)
        self.save_config()
        self.refresh_tasks()

    def move_selected_task(self, delta: int) -> None:
        """上移/下移选中任务；列表顺序就是监控检查与预抢候选顺序。"""
        selection = self.monitor_tree.selection()
        if not selection:
            messagebox.showinfo("提示", "请先在列表中选择一个任务")
            return
        idx = self.task_rows.get(selection[0])
        tasks = self.config_data.get("tasks") or []
        if idx is None:
            return
        new_idx = idx + int(delta)
        if not (0 <= new_idx < len(tasks)):
            return
        name = str(tasks[idx].get("name", ""))
        tasks[idx], tasks[new_idx] = tasks[new_idx], tasks[idx]
        self.save_config()
        self.refresh_tasks()
        for iid, row_idx in self.task_rows.items():
            if row_idx == new_idx:
                self.monitor_tree.selection_set(iid)
                self.monitor_tree.focus(iid)
                break
        self.append_log(f"已调整任务顺序：{name} {'上移' if delta < 0 else '下移'}")
        if self.monitor_thread and self.monitor_thread.is_alive():
            self.show_toast(
                "任务顺序已调整",
                "监控正在运行，新顺序将在下次开始监控后生效",
                kind="warning", duration=2800,
            )

    def speed_up_tasks(self) -> None:
        """把已启用火车任务统一提速到 5 秒以内，并开启开售抢票。"""
        tasks = self.config_data.get("tasks") or []
        targets: list[tuple[dict, int, int]] = []
        for task in tasks:
            if task.get("type") != "train" or not task.get("enabled", True):
                continue
            try:
                old_interval = int(task.get("interval") or 0)
            except Exception:
                old_interval = 0
            new_interval = old_interval if 0 < old_interval <= 5 else 5
            if new_interval != old_interval or not task.get("sale_burst", True):
                targets.append((task, old_interval, new_interval))
        if not targets:
            messagebox.showinfo(
                "一键提速",
                "已启用的火车任务都已经在 5 秒以内，且已开启开售抢票。",
                parent=self,
            )
            return
        names = "、".join(str(task.get("name", "")) for task, _, _ in targets[:5])
        if len(targets) > 5:
            names += f" 等 {len(targets)} 个"
        if not messagebox.askyesno(
            "一键提速",
            f"将把以下已启用火车任务的间隔调整到 5 秒以内（已小于 5 秒的保持不动），"
            f"并开启开售抢票：\n\n{names}\n\n"
            "请确认不会与其它监控任务叠加出过高请求量。继续？",
            parent=self,
        ):
            return
        for task, _old, new_interval in targets:
            task["interval"] = new_interval
            task["sale_burst"] = True
        self.save_config()
        self.refresh_tasks()
        self.append_log(f"[监控] 一键提速：已调整 {len(targets)} 个火车任务")
        if self.monitor_thread and self.monitor_thread.is_alive():
            self.show_toast(
                "任务已提速",
                "监控正在运行，新间隔将在下次开始监控后生效",
                kind="warning", duration=3200,
            )

    def toggle_selected_task(self) -> None:
        """启用/停用选中的监控任务；停用只是跳过检查，不会删除任务。"""
        selection = self.monitor_tree.selection()
        if not selection:
            messagebox.showinfo("提示", "请先在列表中选择一个任务")
            return
        idx = self.task_rows.get(selection[0])
        tasks = self.config_data.get("tasks") or []
        if idx is None or not (0 <= idx < len(tasks)):
            return
        task = tasks[idx]
        name = str(task.get("name", ""))
        new_state = not bool(task.get("enabled", True))
        task["enabled"] = new_state
        self._monitor_enabled[name] = new_state
        self.save_config()
        self.refresh_tasks()
        for iid, row_idx in self.task_rows.items():
            if row_idx == idx:
                self.monitor_tree.selection_set(iid)
                self.monitor_tree.focus(iid)
                break
        self.append_log(f"已{'启用' if new_state else '停用'}监控任务：{name}")
        self.show_toast(
            "任务已启用" if new_state else "任务已停用",
            "下次检查将生效" if new_state else "停止检查但保留任务，可随时重新启用",
            kind="info", duration=2400,
        )

    def load_selected_task(self, event=None) -> None:
        """把选中的监控任务回填到对应查询页，便于修改后重新加入监控。"""
        selection = self.monitor_tree.selection()
        if not selection:
            messagebox.showinfo("提示", "请先在列表中选择一个任务")
            return
        idx = self.task_rows.get(selection[0])
        tasks = self.config_data.get("tasks") or []
        if idx is None or not (0 <= idx < len(tasks)):
            return
        task = tasks[idx]
        ttype = task.get("type", "train")
        name = str(task.get("name", ""))
        if ttype == "train":
            date_s = str(task.get("date") or "")
            if self._valid_date(date_s):
                self.t_date.set(date_s)
            for key, var in (("from", self.t_from), ("to", self.t_to)):
                val = str(task.get(key) or "").strip()
                if val:
                    var.set(val)
            self.t_trains.set(",".join(task.get("trains") or []))
            self.t_after.set(str(task.get("depart_after") or ""))
            self.t_before.set(str(task.get("depart_before") or ""))
            self.t_presale.set(bool(task.get("presale_wait", True)))
            self.t_auto_book.set(bool(task.get("auto_book", False)))
            seats = task.get("seats") or []
            if seats:
                for seat_name, var in self.t_seats.items():
                    var.set(seat_name in seats)
            ticket_type = task.get("ticket_type") or "成人票"
            if ticket_type in th.TRAIN_TICKET_TYPES:
                self.t_ticket_type.set(ticket_type)
            train_kind = task.get("train_kind") or "全部"
            if train_kind in th.TRAIN_KIND_VALUES:
                self.t_train_kind.set(train_kind)
            self.t_sale_time.set(str(task.get("sale_time") or ""))
            try:
                self.t_sale_advance.set(str(int(task.get("sale_advance", 10) or 0)))
            except Exception:
                self.t_sale_advance.set("10")
            interval_value = str(task.get("interval") or "5")
            self.t_interval.set(
                interval_value if interval_value in TRAIN_INTERVAL_CHOICES else "5"
            )
            self.t_sale_burst.set(bool(task.get("sale_burst", True)))
            self.notebook.select(self.train_tab)
            msg = "已填入火车/高铁页；修改后点「加入监控」会另存为新任务"
        elif ttype == "flight":
            date_s = str(task.get("date") or "")
            if self._valid_date(date_s):
                self.f_date.set(date_s)
            for key, var in (("from", self.f_from), ("to", self.f_to)):
                val = str(task.get(key) or "").strip()
                if val:
                    var.set(val)
            self.f_target.set(str(task.get("target_price") or self.f_target.get()))
            browser = str(task.get("browser") or "auto")
            if browser in ("auto", "chrome", "edge"):
                self.f_browser.set(browser)
            self.f_headless.set(bool(task.get("headless", True)))
            self.f_direct_only.set(bool(task.get("direct_only", False)))
            self.f_after.set(str(task.get("depart_after") or ""))
            self.f_before.set(str(task.get("depart_before") or ""))
            interval_value = str(task.get("interval") or "300")
            self.f_interval.set(
                interval_value if interval_value in FLIGHT_INTERVAL_CHOICES else "300"
            )
            self.notebook.select(self.flight_tab)
            msg = "已填入机票页；修改后点「加入监控」会另存为新任务"
        else:
            messagebox.showinfo("提示", "该任务类型暂不支持回填")
            return
        self.append_log(f"已载入监控任务条件：{name}（原任务不变）")
        self.show_toast("已载入条件", msg, kind="info", duration=3000)

    def start_monitor(self) -> None:
        if self.monitor_thread and self.monitor_thread.is_alive():
            return
        tasks = [dict(t) for t in (self.config_data.get("tasks") or [])]
        if not tasks:
            messagebox.showwarning("提示", "还没有监控任务，请先在「火车/高铁」「机票」页点击「加入监控」。")
            return
        enabled_tasks = [t for t in tasks if t.get("enabled", True)]
        if not enabled_tasks:
            messagebox.showwarning("提示", "所有监控任务都已停用，请先选中任务并点击「启用/停用」启用至少一个。")
            return
        auto_book_tasks = [
            t for t in tasks if t.get("type") == "train" and t.get("auto_book")
        ]
        for task in auto_book_tasks:
            if self._manual_passenger_mode():
                manual_name = self.b_passenger.get().strip()
                manual_id = self.b_idno.get().strip()
                if manual_name:
                    task["passenger_name"] = manual_name
                if manual_id:
                    task["passenger_id"] = manual_id
                task.pop("passengers", None)
            else:
                passengers = self._booking_passengers()
                if passengers is not None:
                    task["passengers"] = passengers
            preferences = self._booking_preferences()
            if preferences["seat_positions"]:
                task["seat_positions"] = preferences["seat_positions"]
            else:
                task.pop("seat_positions", None)
            if any(preferences["berth"].values()):
                task["berth_pref"] = preferences["berth"]
            else:
                task.pop("berth_pref", None)
            task["quiet_carriage"] = bool(preferences["quiet_carriage"])
        enabled_auto_book = [t for t in auto_book_tasks if t.get("enabled", True)]
        if enabled_auto_book and not self.book_logged_in:
            if not messagebox.askyesno(
                "未登录 12306",
                "有任务启用了自动下单，但当前尚未登录 12306。\n\n"
                "建议先到「下单」页扫码登录后再开始监控；也可以在监控运行期间登录。\n"
                "未登录时命中只会提醒，不会自动提交订单。\n\n仍要开始监控吗？",
                parent=self,
            ):
                return
        state_check = th.State(
            BASE_DIR / (self.config_data.get("state_file") or "tickethunter_state.json")
        )
        enabled_uncertain = [
            str(t.get("name", "")) for t in enabled_auto_book
            if state_check.is_uncertain(str(t.get("name", "")))
        ]
        if enabled_uncertain:
            names = "\n".join(f"  - {name}" for name in enabled_uncertain)
            if not messagebox.askyesno(
                "订单待核对",
                "以下任务上次自动下单没有拿到明确结果：\n\n"
                f"{names}\n\n"
                "12306 可能已经生成订单。请先登录 12306 订单页核对：\n"
                "确认没有订单后，点“是”清除待核对标记并继续开始监控；\n"
                "如果已有订单请点“否”，避免重复下单。",
                parent=self,
            ):
                return
            for name in enabled_uncertain:
                state_check.clear_uncertain(name)
            self.append_log(
                f"[监控] 已清除 {len(enabled_uncertain)} 个任务的订单待核对标记"
            )
        self._login_lost = False
        self.save_config()
        self._monitor_enabled = {
            str(t.get("name", "")): bool(t.get("enabled", True)) for t in tasks
        }
        self.monitor_stop.clear()
        self.monitor_start_btn.configure(state="disabled")
        self.monitor_stop_btn.configure(state="normal")
        self.monitor_status.set("监控运行中…")
        self._set_header_status("监控运行中", "#22c55e")
        self.append_log(
            f"开始监控，共 {len(tasks)} 个任务（启用 {len(enabled_tasks)} 个）"
        )
        self.monitor_thread = threading.Thread(
            target=self._monitor_loop,
            args=(tasks, bool(self.cart_stop_after_book.get())),
            daemon=True,
        )
        self.monitor_thread.start()

    def stop_monitor(self) -> None:
        if self.monitor_thread and self.monitor_thread.is_alive():
            self.monitor_stop.set()
            self.monitor_status.set("正在停止…")
            self._set_header_status("正在停止…", "#f59e0b")
        else:
            self.monitor_status.set("未开始")

    def _monitor_loop(self, tasks: list[dict], stop_after_book: bool = False) -> None:
        notifier = GuiNotifier(
            self.config_data.get("notify") or {"console": True},
            lambda title, body: self.post(self._on_notify, title, body),
        )
        state = th.State(BASE_DIR / (self.config_data.get("state_file") or "tickethunter_state.json"))
        train_client = th.Train12306(stations_file=str(STATIONS_FILE))
        monitor_train_client = th.QueryCacheClient(train_client, ttl=0.35)
        flight_client: th.FlightClient | None = None
        next_run: dict[int, float] = {}
        waiting_logged: set[str] = set()
        login_checked_3m: set[str] = set()
        login_checked_1m: set[str] = set()
        final_synced: set[str] = set()
        auto_book_done = False
        auto_book_uncertain = False

        def check_login_before_sale(label: str) -> None:
            client = self.book_client
            if client is None:
                return
            try:
                valid = client.is_logged_in()
            except Exception as exc:
                th.LOG.warning("开售前 %s 登录复查失败（网络/接口错误）: %s", label, exc)
                self.post(self.append_log, f"[下单] 开售前 {label} 登录复查失败: {exc}")
                return
            if valid:
                th.LOG.info("开售前 %s 登录复查通过", label)
                self.post(self.append_log, f"[下单] 开售前 {label} 登录复查通过")
                return
            self.book_logged_in = False
            self._login_lost = True
            th.LOG.warning("开售前 %s 登录复查：登录已失效", label)
            self.post(
                self.append_log,
                f"[下单] 开售前 {label} 登录复查：登录已失效，自动下单任务已暂停，"
                "正在切换到下单页并刷新二维码，请扫码恢复。",
            )
            self.post(self.book_status.set, "登录已失效，正在刷新二维码")
            self.post(
                self.show_toast, "登录已失效",
                f"开售前 {label} 复查发现登录已失效，自动下单任务已暂停；已切到下单页，请扫码恢复",
                "warning", 6000,
            )
            self.post(self._begin_login_recovery, label)
        has_presale = any(
            t.get("type") == "train" and t.get("presale_wait") for t in tasks
        )
        clock_offset = 0.0
        if has_presale:
            try:
                clock_info = train_client.sync_clock(samples=5, timeout=8)
                clock_offset = float(clock_info.get("offset", 0.0))
                th.LOG.info(
                    "12306 服务器校时完成：偏差 %+.2f 秒（RTT %.0f ms）",
                    clock_offset, float(clock_info.get("rtt", 0.0)) * 1000,
                )
                self.post(
                    self.show_toast, "12306 校时完成",
                    f"服务器时间偏差 {clock_offset:+.2f} 秒"
                    f"（RTT {float(clock_info.get('rtt', 0.0)) * 1000:.0f} ms）",
                    "info", 2800,
                )
            except Exception as exc:
                th.LOG.warning("12306 服务器校时失败，将使用本机时间: %s", exc)
        last_clock_sync = time.time()
        try:
            while not self.monitor_stop.is_set():
                if has_presale and time.time() - last_clock_sync >= 600:
                    last_clock_sync = time.time()
                    try:
                        clock_info = train_client.sync_clock(samples=3, timeout=6)
                        clock_offset = float(clock_info.get("offset", 0.0))
                        th.LOG.info(
                            "12306 服务器校时更新：偏差 %+.2f 秒（RTT %.0f ms）",
                            clock_offset, float(clock_info.get("rtt", 0.0)) * 1000,
                        )
                    except Exception as exc:
                        th.LOG.warning("12306 服务器校时更新失败，继续使用上次偏差: %s", exc)
                for i, task in enumerate(tasks):
                    if self.monitor_stop.is_set():
                        break
                    now = time.time()
                    if now < next_run.get(i, 0):
                        continue
                    task_name = str(task.get("name", ""))
                    if not self._monitor_enabled.get(task_name, False):
                        continue
                    if (
                        stop_after_book and (auto_book_done or auto_book_uncertain)
                        and task.get("type", "train") == "train" and task.get("auto_book")
                        and not task.get("continue_after_book")
                    ):
                        skip_text = (
                            "已由其他候选下单，跳过" if auto_book_done
                            else "已有订单待核对，跳过"
                        )
                        self.post(self._set_task_status, task_name, skip_text)
                        next_run[i] = now + 3600
                        continue
                    base_interval = max(2, int(task.get("interval", 5)))
                    ttype = task.get("type", "train")
                    if ttype == "train":
                        # 每次真实查询的响应头都会低权重更新时钟偏差，不额外发校时请求。
                        clock_offset = float(getattr(train_client, "clock_offset", clock_offset))
                    if ttype == "train" and task.get("auto_book") and self._login_lost:
                        if self.book_logged_in:
                            self._login_lost = False
                        else:
                            self.post(
                                self._set_task_status, task_name,
                                "登录失效，等待扫码后恢复自动下单",
                            )
                            next_run[i] = now + 2.0
                            continue
                    if ttype == "train" and task.get("auto_book") and state.is_uncertain(task_name):
                        if stop_after_book:
                            auto_book_uncertain = True
                        self.post(
                            self._set_task_status, task_name,
                            "订单待核对，请查 12306 后重新开始监控",
                        )
                        next_run[i] = now + 3600
                        continue
                    plan = None
                    if ttype == "train" and task.get("presale_wait"):
                        try:
                            try:
                                advance = int(task.get("sale_advance") or 0)
                            except Exception:
                                advance = 0
                            plan = th.train_presale_plan(
                                str(task.get("date", "")),
                                sale_time=str(task.get("sale_time") or ""),
                                advance_seconds=advance,
                                offset_seconds=clock_offset,
                                base_interval=base_interval,
                                sale_burst=bool(task.get("sale_burst", True)),
                            )
                        except Exception:
                            plan = None
                        if plan is not None and not plan["query"]:
                            sale_dt = plan.get("sale_datetime")
                            sale_date = plan.get("sale_date")
                            sale_text = (
                                sale_dt.strftime("%Y-%m-%d %H:%M")
                                if sale_dt else str(sale_date or task.get("date"))
                            )
                            if task.get("sale_time") and sale_dt:
                                status_sale = sale_dt.strftime("%m-%d %H:%M")
                            elif sale_dt:
                                status_sale = sale_dt.strftime("%Y-%m-%d")
                            else:
                                status_sale = sale_text
                            self.post(
                                self._set_task_status, task_name,
                                f"等待开售 {status_sale}",
                            )
                            remaining = max(0.0, float(plan.get("seconds_until_ready") or 0))
                            if task_name not in waiting_logged:
                                waiting_logged.add(task_name)
                                th.LOG.info(
                                    "[%s] 尚未开售，预计 %s 开售（还需 %.0f 分钟），等待中",
                                    task_name, sale_text, remaining / 60.0,
                                )
                            # 开售前 3 分钟 / 1 分钟复查登录；1 分钟时做一次最终校时。
                            if task.get("auto_book") and self.book_logged_in:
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
                                    last_clock_sync = time.time()
                                    th.LOG.info(
                                        "开售前最终校时完成：偏差 %+.2f 秒（RTT %.0f ms）",
                                        clock_offset, float(clock_info.get("rtt", 0.0)) * 1000,
                                    )
                                    self.post(
                                        self.append_log,
                                        f"[下单] 开售前最终校时完成：偏差 {clock_offset:+.2f} 秒",
                                    )
                                except Exception as exc:
                                    th.LOG.warning("开售前最终校时失败: %s", exc)
                            next_run[i] = now + max(0.2, th.presale_wait_delay(remaining))
                            continue
                        waiting_logged.discard(task_name)
                    if plan is not None:
                        delay = max(0.0, float(plan["next_delay"]))
                        jitter = 0.0
                        if plan["phase"] == "burst":
                            # 冲刺阶段只加很小的抖动，避免 0.5/1/2/5 秒阶梯被明显拉长
                            jitter = random.uniform(0.0, 0.05)
                        elif plan["phase"] == "normal":
                            jitter = random.uniform(0, min(2, base_interval * 0.05))
                        next_run[i] = now + delay + jitter
                    else:
                        next_run[i] = now + base_interval + random.uniform(
                            0, min(2, base_interval * 0.05)
                        )
                    if ttype == "train" and task.get("auto_book") and state.is_booked(task_name):
                        if stop_after_book:
                            auto_book_done = True
                        self.post(self._set_task_status, task_name, "已下单，任务完成")
                        next_run[i] = now + 3600
                        continue
                    self.post(self._set_task_status, task_name, "检查中…")
                    try:
                        hit = False
                        if ttype == "train":
                            book_client = self.book_client if self.book_logged_in else None
                            hit = th.handle_train_task(
                                task, monitor_train_client, notifier, state, book_client=book_client,
                                clock_offset=clock_offset,
                            )
                        elif ttype == "flight":
                            if flight_client is None:
                                flight_client = th.FlightClient(
                                    headless=bool(task.get("headless", True)),
                                    browser=str(task.get("browser", "auto")),
                                )
                            hit = th.handle_flight_task(task, notifier, state, flight_client)
                        booked = bool(
                            ttype == "train" and task.get("auto_book")
                            and state.is_booked(task_name)
                        )
                        uncertain = bool(
                            ttype == "train" and task.get("auto_book")
                            and state.is_uncertain(task_name)
                        )
                        if booked and stop_after_book:
                            auto_book_done = True
                            th.LOG.info(
                                "自动下单成功，后续自动下单候选将跳过（列表顺序即候选顺序）"
                            )
                        if booked:
                            order_id = state.get_booked_order_id(task_name)
                            if order_id:
                                self.post(self._set_pending_order, order_id)
                        if uncertain:
                            if stop_after_book:
                                auto_book_uncertain = True
                            status_text = f"{time.strftime('%H:%M:%S')} 订单待核对，请查 12306"
                        elif booked:
                            status_text = f"{time.strftime('%H:%M:%S')} 已下单，请支付"
                        else:
                            status_text = (
                                f"{time.strftime('%H:%M:%S')} "
                                f"{'命中，已提醒' if hit else '未命中'}"
                            )
                        self.post(self._set_task_status, task_name, status_text)
                    except Exception as exc:
                        th.LOG.error("任务执行失败 [%s]: %s", task.get("name", task.get("type")), exc)
                        self.post(self._set_task_status, task_name, "检查出错")
                        if ttype == "train":
                            # 查询/接口异常时短暂退避，避免提速后继续高频冲击 12306。
                            fail_delay = max(5, min(60, base_interval * 2))
                            next_run[i] = time.time() + fail_delay
                            th.LOG.warning(
                                "[%s] 查询/下单异常，自动退避 %.0f 秒后再试", task_name, fail_delay
                            )
                # 按最近到期任务自适应休眠：冲刺 1 秒间隔时不再被固定 1 秒轮询拖慢
                now_wait = time.time()
                due_times = [
                    next_run.get(idx, 0)
                    for idx, task_item in enumerate(tasks)
                    if self._monitor_enabled.get(str(task_item.get("name", "")), False)
                ]
                if due_times:
                    wait_seconds = min(due_times) - now_wait
                    wait_seconds = min(1.0, max(0.05, wait_seconds))
                else:
                    wait_seconds = 1.0
                self.monitor_stop.wait(wait_seconds)
        finally:
            if flight_client is not None:
                flight_client.close()
            self.post(self._monitor_finished)

    def _monitor_finished(self) -> None:
        self.monitor_start_btn.configure(state="normal")
        self.monitor_stop_btn.configure(state="disabled")
        self.monitor_status.set("已停止")
        self._set_header_status("监控未运行", "#94a3b8")
        self.append_log("监控已停止")

    def _on_notify(self, title: str, body: str) -> None:
        self.append_log(f"【提醒】{title}\n{body}")
        try:
            self.bell()
        except Exception:
            pass
        lines = body.splitlines()
        short = "\n".join(lines[:6])
        if len(lines) > 6:
            short += "\n…（完整内容见运行日志）"
        self.show_toast(title, short, kind="success", duration=8000)

    # ------------------------------------------------------------------
    # 下单页
    # ------------------------------------------------------------------
    def _build_book_tab(self) -> None:
        tab = self.book_tab
        default_date = (date_cls.today() + timedelta(days=1)).strftime("%Y-%m-%d")
        self.b_date = tk.StringVar(value=default_date)
        self.b_from = tk.StringVar(value="北京")
        self.b_to = tk.StringVar(value="上海")
        self.b_train = tk.StringVar(value="")
        self.b_seat = tk.StringVar(value="二等座")
        self.b_ticket_type = tk.StringVar(value="成人票")
        self.b_passenger = tk.StringVar(value="")
        self.b_idno = tk.StringVar(value="")
        self.b_pax_summary = tk.StringVar(value="未选择（可直接填写上方单乘客）")
        self.book_status = tk.StringVar(value="尚未登录")

        cond = ttk.LabelFrame(tab, text="订单信息（本页用于登录、乘车人与手动提交；自动下单由监控任务触发）", padding=6)
        cond.pack(fill="x")
        self._entry_row(
            cond,
            [
                ("日期", self.b_date, 12, "date"),
                ("出发站", self.b_from, 10),
                ("到达站", self.b_to, 10),
                ("车次", self.b_train, 10),
            ],
            row=0,
        )
        self._entry_row(
            cond,
            [
                ("乘客姓名(可选)", self.b_passenger, 10),
                ("证件号(可选)", self.b_idno, 18),
            ],
            row=1,
        )
        self.b_passenger.trace_add("write", self._on_manual_passenger_changed)
        self.b_idno.trace_add("write", self._on_manual_passenger_changed)
        seat_row = ttk.Frame(cond)
        seat_row.grid(row=2, column=0, columnspan=8, sticky="w", pady=(4, 0))
        ttk.Label(seat_row, text="票种:").pack(side="left", padx=(0, 4))
        ttk.Combobox(
            seat_row, textvariable=self.b_ticket_type, values=th.TRAIN_TICKET_TYPES,
            width=8, state="readonly",
        ).pack(side="left", padx=(0, 14))
        ttk.Label(seat_row, text="席别:").pack(side="left", padx=(0, 4))
        ttk.Combobox(
            seat_row, textvariable=self.b_seat, values=tuple(th.SEAT_CODES.keys()),
            width=10, state="readonly",
        ).pack(side="left", padx=(0, 16))
        ttk.Label(seat_row, text="票种用于手动单乘客；多乘客在下方选择。",
                  foreground="#6b7280").pack(side="left")
        pax_row = ttk.Frame(cond)
        pax_row.grid(row=3, column=0, columnspan=8, sticky="w", pady=(4, 0))
        ttk.Label(pax_row, text="多乘客/位置偏好:").pack(side="left", padx=(0, 4))
        ttk.Button(pax_row, text="选择乘车人/偏好…", command=self.open_passenger_dialog).pack(side="left")
        ttk.Label(
            pax_row, textvariable=self.b_pax_summary, width=32, anchor="w",
            foreground="#334155",
        ).pack(side="left", padx=10)
        ttk.Button(pax_row, text="读取乘车人", command=self.load_passengers).pack(side="left")

        btn_frame = ttk.Frame(tab)
        btn_frame.pack(fill="x", pady=(4, 0))
        ttk.Button(btn_frame, text="① 扫码登录 12306", style="Accent.TButton", command=self.start_qr_login).pack(side="left")
        ttk.Button(btn_frame, text="导入 Cookie 文件", command=self.import_cookie).pack(side="left", padx=8)
        ttk.Button(btn_frame, text="② 提交订单", command=self.submit_book).pack(side="left")
        ttk.Button(btn_frame, text="③ 待支付订单", command=self.open_payment_page).pack(side="left", padx=8)
        ttk.Label(btn_frame, textvariable=self.book_status).pack(side="right")

        body = ttk.Frame(tab)
        body.pack(fill="both", expand=True, pady=(6, 0))
        qr_box = ttk.LabelFrame(body, text="扫码登录二维码（用 12306 App 扫描）", padding=4)
        qr_box.pack(side="left", fill="y")
        self.qr_label = tk.Label(
            qr_box, text="尚未获取二维码", width=26, height=12,
            bg="#ffffff", fg="#6b7280", relief="groove",
        )
        self.qr_label.pack()

        tips = ttk.LabelFrame(body, text="使用说明", padding=10)
        tips.pack(side="left", fill="both", expand=True, padx=(12, 0))
        text = tk.Text(tips, wrap="word", relief="flat", bg="#f5f6f8", font=("Microsoft YaHei UI", 10))
        text.pack(fill="both", expand=True)
        text.insert(
            "1.0",
            "1) 在「火车/高铁」页查询并选中车次 → 点「填入下单页」，自动带上日期、区间、车次、席别和票种。\n"
            "2) 点「① 扫码登录 12306」用 App 扫码，或导入浏览器导出的 cookie JSON。\n"
            "3) 点「② 提交订单」尝试下单；成功后可在弹窗里打开待支付订单页，或随时点「③ 待支付订单」，须在 30 分钟内自行支付。\n\n"
            "提示：自动下单不是本页按钮——请在「火车/高铁」页勾选「命中自动下单」并加入监控，"
            "或在「多段路线」结果中点「加入监控/自动下单」。自动下单受 12306 改版及滑块/短信验证影响，属实验性功能。\n"
            "多段路线只有火车段可自动下单；航班段需在携程手动购买。多段路线的多个火车段会拆成独立任务、分别提交订单，可能只成功部分。\n"
            "乘客与偏好只存内存，不写入配置文件，也不保存账号密码。\n"
            "「选择乘车人/偏好」可多选最多 5 人，双击已选乘客行或点「切换所选行票种」可逐人切换票种；座位/铺位/静音未开放时会自动降级。\n"
            "监控自动下单会临时使用本页乘客与偏好；二维码过期请重新点「扫码登录」。",
        )
        text.configure(state="disabled")

    def _begin_login_recovery(self, label: str) -> None:
        """登录失效时切到下单页并自动刷新二维码；扫码成功后自动下单任务恢复。"""
        if self._closing:
            return
        try:
            self.notebook.select(self.book_tab)
        except Exception:
            pass
        if not self.book_logged_in:
            self.append_log(f"[下单] 开售前 {label} 登录失效，自动打开扫码入口")
        if self.book_thread and self.book_thread.is_alive():
            return
        if not self.book_logged_in:
            self.start_qr_login()

    def start_qr_login(self) -> None:
        if self.book_thread and self.book_thread.is_alive():
            messagebox.showinfo("提示", "正在等待扫码，请先扫码或等待其超时。")
            return
        qr_path = BASE_DIR / "12306_qr.png"
        try:
            qr_path.unlink()
        except OSError:
            pass
        self.book_client = th.Train12306(stations_file=str(STATIONS_FILE))
        self.book_logged_in = False
        self.qr_image = None
        self.qr_label.configure(image="", text="正在获取二维码…", width=26, height=12)
        self.book_status.set("正在获取二维码…")
        self.append_log("[下单] 开始扫码登录")

        def worker():
            try:
                self.book_client.login_by_qr(qr_path=qr_path, timeout=180)
                self.book_logged_in = True
                self.post(self._qr_done, True, "登录成功，可以提交订单")
            except Exception as exc:
                self.post(self._qr_done, False, f"登录失败: {exc}")

        self.book_thread = threading.Thread(target=worker, daemon=True)
        self.book_thread.start()
        self.after(300, lambda: self._poll_qr(qr_path))

    def _poll_qr(self, qr_path: Path) -> None:
        if self.book_thread and self.book_thread.is_alive():
            if qr_path.exists():
                try:
                    image = tk.PhotoImage(file=str(qr_path))
                    self.qr_image = image
                    # 图片模式下 width/height 的单位是像素；不重置会把 199px 的二维码压成 26x12。
                    self.qr_label.configure(image=image, text="", width=0, height=0)
                    if self.book_status.get().startswith("正在获取"):
                        self.book_status.set("请用 12306 App 扫码登录")
                except Exception:
                    pass
            if not self._closing:
                self.after(400, lambda: self._poll_qr(qr_path))

    def _qr_done(self, ok: bool, message: str) -> None:
        self.book_status.set(message)
        self.append_log(f"[下单] {message}")
        if ok:
            self._login_lost = False
            messagebox.showinfo("登录成功", "扫码成功，可以提交订单了。")
            self.load_passengers()
        else:
            self.qr_image = None
            try:
                self.qr_label.configure(
                    image="", text="二维码不可用\n请重新点击扫码登录", width=26, height=12
                )
            except Exception:
                pass
            messagebox.showerror("登录失败", message)

    def load_passengers(self) -> None:
        """从已登录的 12306 会话读取常用乘车人。"""
        if not self.book_client or not self.book_logged_in:
            messagebox.showinfo("提示", "请先扫码登录 12306 或导入 Cookie 文件。")
            return
        if self.passenger_thread and self.passenger_thread.is_alive():
            return
        client = self.book_client
        self.book_status.set("正在读取常用乘车人…")

        def worker():
            try:
                passengers = client.get_passenger_list()
                self.post(self._set_passengers, passengers)
            except Exception as exc:
                self.post(self._passenger_failed, str(exc))

        self.passenger_thread = threading.Thread(target=worker, daemon=True)
        self.passenger_thread.start()

    @staticmethod
    def _passenger_label(passenger: dict) -> str:
        name = str(passenger.get("passenger_name") or "").strip()
        id_no = str(passenger.get("passenger_id_no") or "")
        masked = f"{id_no[:3]}***{id_no[-4:]}" if len(id_no) >= 8 else id_no
        type_name = {"1": "成人", "2": "儿童", "3": "学生"}.get(
            str(passenger.get("passenger_type") or ""), ""
        )
        tag = f"{type_name} · " if type_name else ""
        return f"{name}（{tag}{masked}）"

    def _manual_passenger_mode(self) -> bool:
        return bool(self.b_passenger.get().strip() or self.b_idno.get().strip())

    def _booking_passengers(self) -> list[dict] | None:
        if self._manual_passenger_mode():
            return None
        if self._selected_passengers:
            return [dict(p) for p in self._selected_passengers]
        return None

    def _booking_preferences(self) -> dict:
        return {
            "seat_positions": list(self._seat_positions),
            "berth": dict(self._berth_pref),
            "quiet_carriage": bool(self._quiet_carriage),
        }

    def _on_manual_passenger_changed(self, *_args) -> None:
        if self._suppress_manual_passenger_edit:
            return
        if self._manual_passenger_mode() and (
            self._selected_passengers or self._seat_positions
            or any(self._berth_pref.values()) or self._quiet_carriage
        ):
            self._selected_passengers = []
            self._seat_positions = []
            self._berth_pref = {"lower": 0, "middle": 0, "upper": 0}
            self._quiet_carriage = False
        self._update_pax_summary()

    def _update_pax_summary(self) -> None:
        if not hasattr(self, "b_pax_summary"):
            return
        if self._manual_passenger_mode():
            self.b_pax_summary.set("手动单乘客：使用上方姓名/证件号")
            return
        if not self._selected_passengers:
            self.b_pax_summary.set("未选择（可直接填写上方单乘客）")
            return
        names = "、".join(
            str(p.get("passenger_name") or "") for p in self._selected_passengers
        )
        if len(names) > 14:
            names = names[:13] + "…"
        text = f"{names}（{len(self._selected_passengers)}人）"
        bits: list[str] = []
        if self._seat_positions:
            bits.append("座" + "/".join(sorted(self._seat_positions)))
        if any(self._berth_pref.values()):
            bits.append(
                f"铺{self._berth_pref['lower']}/{self._berth_pref['middle']}/{self._berth_pref['upper']}"
            )
        if self._quiet_carriage:
            bits.append("静音")
        if bits:
            text += " · " + " · ".join(bits)
        self.b_pax_summary.set(text)

    def open_passenger_dialog(self) -> None:
        if not self._passenger_list:
            messagebox.showinfo("提示", "请先扫码登录并读取常用乘车人，再选择多乘客和位置偏好。")
            return
        if self._passenger_dialog is not None and self._passenger_dialog.winfo_exists():
            self._passenger_dialog.lift()
            return
        dialog = tk.Toplevel(self)
        dialog.title("乘车人与位置偏好")
        dialog.transient(self)
        dialog.resizable(False, False)
        dialog.configure(bg=BG)
        close = lambda: self._close_passenger_dialog(dialog)
        dialog.protocol("WM_DELETE_WINDOW", close)
        main = ttk.Frame(dialog, padding=12)
        main.pack(fill="both", expand=True)

        ttk.Label(main, text="常用乘车人（最多 5 人；按住 Ctrl / Shift 多选）").pack(anchor="w")
        list_row = ttk.Frame(main)
        list_row.pack(fill="x", pady=(4, 0))
        lb = tk.Listbox(
            list_row, selectmode="extended", height=6, width=48, exportselection=False,
            activestyle="none",
        )
        sb = ttk.Scrollbar(list_row, orient="vertical", command=lb.yview)
        lb.configure(yscrollcommand=sb.set)
        lb.pack(side="left", fill="both", expand=True)
        sb.pack(side="left", fill="y")
        for passenger in self._passenger_list:
            lb.insert("end", self._passenger_label(passenger))
        selected_ids = {str(p.get("passenger_id_no") or "") for p in self._selected_passengers}
        for idx, passenger in enumerate(self._passenger_list):
            if str(passenger.get("passenger_id_no") or "") in selected_ids:
                lb.selection_set(idx)

        ttk.Label(
            main,
            text="已选乘车人的票种（上方多选；双击下方某行切换：默认→成人→学生→儿童）",
        ).pack(anchor="w", pady=(8, 0))
        selected_types = tk.Listbox(
            main, height=5, width=48, exportselection=False, activestyle="none"
        )
        selected_types.pack(fill="x", pady=(4, 0))
        ticket_labels = {"1": "成人票", "3": "学生票", "2": "儿童票"}
        type_cycle = ("", "1", "3", "2")
        override_map: dict[str, str] = {}
        for previous in self._selected_passengers:
            pid = str(previous.get("passenger_id_no") or "")
            old_type = str(previous.get("ticket_type") or "")
            contact = next(
                (p for p in self._passenger_list if str(p.get("passenger_id_no") or "") == pid),
                None,
            )
            contact_type = str(contact.get("passenger_type") or "1") if contact else "1"
            if pid and old_type and old_type != contact_type:
                override_map[pid] = old_type

        def refresh_selected_types() -> None:
            selected_types.delete(0, "end")
            for idx in lb.curselection():
                passenger = self._passenger_list[idx]
                pid = str(passenger.get("passenger_id_no") or "")
                chosen = override_map.get(pid, "")
                suffix = ticket_labels.get(chosen, "默认（按12306类型）")
                selected_types.insert(
                    "end", f"{self._passenger_label(passenger)} → {suffix}"
                )

        def cycle_selected_type(event=None) -> None:
            indices = list(lb.curselection())
            if not indices:
                return
            if event is not None:
                row = selected_types.nearest(event.y)
            else:
                rows = selected_types.curselection()
                if not rows:
                    return
                row = rows[0]
            if not (0 <= row < len(indices)):
                return
            passenger = self._passenger_list[indices[row]]
            pid = str(passenger.get("passenger_id_no") or "")
            current = override_map.get(pid, "")
            new_code = type_cycle[(type_cycle.index(current) + 1) % len(type_cycle)]
            override_map[pid] = new_code
            refresh_selected_types()
            selected_types.selection_set(row)

        lb.bind("<<ListboxSelect>>", lambda _event=None: refresh_selected_types())
        selected_types.bind("<Double-1>", cycle_selected_type)
        ttk.Button(
            main, text="切换所选行票种", command=lambda: cycle_selected_type(None)
        ).pack(anchor="w", pady=(3, 0))
        refresh_selected_types()

        seat_code = th.SEAT_CODES.get(self.b_seat.get().strip(), "")
        letters = th.SEAT_LAYOUT_LETTERS.get(seat_code, "")
        seat_frame = ttk.LabelFrame(
            main, text="座位关系偏好（可选；选择的位置数须等于乘车人数）", padding=8
        )
        seat_frame.pack(fill="x", pady=(8, 0))
        seat_vars: list[tuple[str, tk.BooleanVar]] = []
        if letters:
            for row_no in (1, 2):
                row_frame = ttk.Frame(seat_frame)
                row_frame.pack(anchor="w")
                ttk.Label(row_frame, text=f"第{row_no}排:", width=6).pack(side="left")
                for letter in letters:
                    pos = f"{row_no}{letter}"
                    var = tk.BooleanVar(value=pos in self._seat_positions)
                    ttk.Checkbutton(
                        row_frame, text=pos, variable=var, onvalue=True, offvalue=False
                    ).pack(side="left", padx=(0, 10))
                    seat_vars.append((pos, var))
        else:
            ttk.Label(
                seat_frame, text="当前席别不支持座位关系偏好（通常仅座席支持）"
            ).pack(anchor="w")

        berth_frame = ttk.LabelFrame(
            main, text="铺位数量偏好（可选；下/中/上之和须等于乘车人数）", padding=8
        )
        berth_frame.pack(fill="x", pady=(8, 0))
        berth_vars: dict[str, tk.IntVar] = {}
        if seat_code in th.BERTH_SEAT_CODES:
            for key, label in (("lower", "下铺"), ("middle", "中铺"), ("upper", "上铺")):
                var = tk.IntVar(value=int(self._berth_pref.get(key, 0)))
                ttk.Label(berth_frame, text=label).pack(side="left", padx=(0, 4))
                tk.Spinbox(berth_frame, from_=0, to=5, width=4, textvariable=var).pack(
                    side="left", padx=(0, 14)
                )
                berth_vars[key] = var
        else:
            ttk.Label(
                berth_frame, text="当前席别不是卧铺，铺位偏好不会生效"
            ).pack(anchor="w")

        quiet_enabled = seat_code in th.QUIET_SEAT_CODES
        quiet_var = tk.BooleanVar(
            value=bool(self._quiet_carriage) if quiet_enabled else False
        )
        quiet_check = ttk.Checkbutton(
            main, text="静音车厢优先（仅二等座；实际以 12306 分配为准）", variable=quiet_var
        )
        quiet_check.pack(anchor="w", pady=(8, 0))
        if not quiet_enabled:
            quiet_check.configure(state="disabled")
        ttk.Label(
            main,
            text="以上均为软偏好；12306 当前列车/席别不支持时会自动降级为系统分配。",
            foreground="#6b7280",
        ).pack(anchor="w", pady=(2, 0))

        def save() -> None:
            indices = list(lb.curselection())
            if not indices:
                messagebox.showinfo("提示", "请至少选择一位乘车人", parent=dialog)
                return
            if len(indices) > 5:
                messagebox.showinfo("提示", "一次订单最多选择 5 位乘车人", parent=dialog)
                return
            selected: list[dict] = []
            for idx in indices:
                passenger = dict(self._passenger_list[idx])
                pid = str(passenger.get("passenger_id_no") or "")
                passenger["ticket_type"] = override_map.get(pid) or str(
                    passenger.get("passenger_type") or "1"
                )
                selected.append(passenger)
            positions = [pos for pos, var in seat_vars if var.get()]
            if positions:
                if len(positions) != len(selected):
                    messagebox.showinfo(
                        "提示", "座位关系选择数量必须等于乘车人数", parent=dialog
                    )
                    return
                if len(selected) == 1 and any(pos.startswith("2") for pos in positions):
                    messagebox.showinfo(
                        "提示", "单人乘客只能选择第一排座位关系", parent=dialog
                    )
                    return
            berth = {"lower": 0, "middle": 0, "upper": 0}
            if berth_vars:
                try:
                    berth = {key: int(var.get()) for key, var in berth_vars.items()}
                except (ValueError, tk.TclError):
                    messagebox.showinfo("提示", "铺位数量必须是 0~5 的整数", parent=dialog)
                    return
                if any(value < 0 or value > 5 for value in berth.values()):
                    messagebox.showinfo("提示", "铺位数量必须是 0~5 的整数", parent=dialog)
                    return
                if sum(berth.values()) > 0 and sum(berth.values()) != len(selected):
                    messagebox.showinfo(
                        "提示", "上/中/下铺数量之和必须等于乘车人数", parent=dialog
                    )
                    return
            self._selected_passengers = selected
            self._seat_positions = positions
            self._berth_pref = berth
            self._quiet_carriage = bool(quiet_var.get())
            self._suppress_manual_passenger_edit = True
            try:
                self.b_passenger.set("")
                self.b_idno.set("")
            finally:
                self._suppress_manual_passenger_edit = False
            self._update_pax_summary()
            self.append_log(
                f"[下单] 已选择 {len(selected)} 位乘车人"
                + (f"，座位关系 {'/'.join(sorted(positions))}" if positions else "")
                + (f"，铺位 {berth['lower']}/{berth['middle']}/{berth['upper']}" if any(berth.values()) else "")
                + ("，静音车厢优先" if self._quiet_carriage else "")
            )
            self._close_passenger_dialog(dialog)

        btn_row = ttk.Frame(main)
        btn_row.pack(fill="x", pady=(10, 0))
        ttk.Button(btn_row, text="取消", command=close).pack(side="right")
        ttk.Button(btn_row, text="保存", style="Accent.TButton", command=save).pack(
            side="right", padx=8
        )

        self._passenger_dialog = dialog
        dialog.update_idletasks()
        dialog_w = max(620, dialog.winfo_reqwidth())
        dialog_h = max(600, dialog.winfo_reqheight())
        x = self.winfo_rootx() + max(0, (self.winfo_width() - dialog_w) // 2)
        y = self.winfo_rooty() + max(0, (self.winfo_height() - dialog_h) // 2)
        dialog.geometry(f"{dialog_w}x{dialog_h}+{x}+{y}")
        dialog.grab_set()

    def _close_passenger_dialog(self, dialog: tk.Toplevel) -> None:
        try:
            self._passenger_dialog = None
            dialog.grab_release()
        except Exception:
            pass
        try:
            dialog.destroy()
        except Exception:
            pass

    def _set_passengers(self, passengers: list[dict]) -> None:
        self._passenger_list = list(passengers)
        if not self._manual_passenger_mode():
            if self._selected_passengers:
                old_by_id = {
                    str(p.get("passenger_id_no") or ""): p for p in self._selected_passengers
                }
                refreshed: list[dict] = []
                for passenger in self._passenger_list:
                    previous = old_by_id.get(str(passenger.get("passenger_id_no") or ""))
                    if previous:
                        item = dict(passenger)
                        item["ticket_type"] = str(
                            previous.get("ticket_type")
                            or item.get("passenger_type") or "1"
                        )
                        refreshed.append(item)
                self._selected_passengers = refreshed
            if not self._selected_passengers and self._passenger_list:
                first = dict(self._passenger_list[0])
                first["ticket_type"] = str(first.get("passenger_type") or "1")
                self._selected_passengers = [first]
            self._update_pax_summary()
        if self._passenger_list:
            self.book_status.set(f"已读取 {len(self._passenger_list)} 位常用乘车人")
            self.append_log(f"[下单] 已读取 {len(self._passenger_list)} 位常用乘车人")
            self.show_toast(
                "乘车人已读取",
                "可在「选择乘车人/偏好…」中多选乘客并设置座位/铺位/静音",
                kind="info", duration=2800,
            )
        else:
            self.book_status.set("没有读取到常用乘车人")
            messagebox.showinfo("提示", "账号下没有读取到常用乘车人")

    def _passenger_failed(self, message: str) -> None:
        self.book_status.set("读取乘车人失败")
        self.append_log(f"[下单] {message}")
        messagebox.showerror("读取乘车人失败", message)

    def import_cookie(self) -> None:
        path = filedialog.askopenfilename(
            title="选择 cookie JSON 文件", filetypes=[("JSON 文件", "*.json"), ("所有文件", "*.*")]
        )
        if not path:
            return
        if self.book_client is None:
            self.book_client = th.Train12306(stations_file=str(STATIONS_FILE))
        self.append_log(f"[下单] 正在载入 cookie: {path}")

        def worker():
            try:
                self.book_client.load_cookies(path)
                ok = self.book_client.is_logged_in()
                self.book_logged_in = ok
                if ok:
                    self._login_lost = False
                msg = "Cookie 登录成功" if ok else "Cookie 已载入，但未确认登录态"
                self.post(self.book_status.set, msg)
                self.post(self.append_log, f"[下单] {msg}")
                if ok:
                    self.post(self.load_passengers)
            except Exception as exc:
                self.post(self.append_log, f"[下单] Cookie 载入失败: {exc}")
                self.post(lambda: messagebox.showerror("Cookie 载入失败", str(exc)))

        threading.Thread(target=worker, daemon=True).start()

    def open_payment_page(self) -> None:
        try:
            webbrowser.open(PAYMENT_URL)
            self.append_log("[下单] 已打开 12306 待支付订单页")
        except Exception as exc:
            self.append_log(f"[下单] 打开 12306 待支付订单页失败: {exc}")
            messagebox.showerror("打开失败", f"无法打开浏览器: {exc}", parent=self)

    def _cancel_pending_countdown(self) -> None:
        if self._pending_countdown_job is not None:
            try:
                self.after_cancel(self._pending_countdown_job)
            except Exception:
                pass
            self._pending_countdown_job = None

    def _set_pending_order(self, order_id: str) -> None:
        order_id = str(order_id or "").strip()
        if not order_id:
            return
        if (
            order_id == self._pending_order_id
            and self._pending_order_deadline > time.time()
        ):
            return
        self._cancel_pending_countdown()
        self._pending_order_id = order_id
        self._pending_order_deadline = time.time() + 30 * 60
        self._pending_reminded = set()
        self.append_log(
            f"[下单] 已记录待支付订单 {order_id}，支付倒计时 30 分钟"
        )
        self._update_payment_countdown()

    def _update_payment_countdown(self) -> None:
        if not self._pending_order_id or self._closing:
            self._pending_countdown_job = None
            return
        remaining = int(self._pending_order_deadline - time.time())
        if remaining <= 0:
            self._pending_order_id = ""
            self._pending_countdown_job = None
            self.book_status.set("待支付订单已超过 30 分钟，请到 12306 确认状态")
            self.append_log("[下单] 待支付订单倒计时结束，请到 12306 确认订单/支付状态")
            self.show_toast(
                "待支付订单超时", "订单可能已被取消，请到 12306 订单页确认",
                "warning", 6000,
            )
            return
        minutes, seconds = divmod(remaining, 60)
        self.book_status.set(
            f"待支付订单 {self._pending_order_id} 剩余 {minutes:02d}:{seconds:02d}"
        )
        for mark, label in ((600, "10 分钟"), (300, "5 分钟"), (120, "2 分钟")):
            if remaining <= mark and mark not in self._pending_reminded:
                self._pending_reminded.add(mark)
                self.show_toast(
                    "待支付提醒",
                    f"订单 {self._pending_order_id} 剩余约 {label}，请尽快到 12306 支付",
                    "warning", 5000,
                )
        self._pending_countdown_job = self.after(1000, self._update_payment_countdown)

    def _on_order_success(self, order_id: str) -> None:
        self.append_log(f"[下单] 成功，订单号: {order_id}")
        self._set_pending_order(order_id)
        if messagebox.askyesno(
            "下单成功",
            f"订单号: {order_id}\n请在 30 分钟内到 12306 完成支付。\n\n"
            "是否现在打开 12306 待支付订单页？",
            parent=self,
        ):
            self.open_payment_page()

    def submit_book(self) -> None:
        if not self.book_client or not self.book_logged_in:
            messagebox.showwarning("未登录", "请先点击「① 扫码登录 12306」或导入 cookie 文件。")
            return
        date_s = self.b_date.get().strip()
        if not self._valid_date(date_s):
            messagebox.showerror("日期错误", "日期格式应为 YYYY-MM-DD")
            return
        if not self._check_train_date(date_s):
            return
        from_s, to_s = self.b_from.get().strip(), self.b_to.get().strip()
        train_code = self.b_train.get().strip()
        if not from_s or not to_s or not train_code:
            messagebox.showerror("条件错误", "请填写出发站、到达站和车次")
            return
        seat = self.b_seat.get().strip()
        if seat not in th.SEAT_CODES:
            messagebox.showerror("席别错误", "请选择支持的席别")
            return
        ticket_type = self.b_ticket_type.get()
        purpose = th.TICKET_PURPOSE_CODES.get(ticket_type, "ADULT")
        if not messagebox.askyesno(
            "确认提交订单",
            f"即将尝试提交：\n\n{date_s}  {from_s} → {to_s}\n车次 {train_code}  票种 {ticket_type}  席别 {seat}\n\n"
            "提交成功后会生成 12306 订单，请在 30 分钟内自行支付。\n确认继续？",
        ):
            return
        passenger_name = self.b_passenger.get().strip()
        passenger_id = self.b_idno.get().strip()
        passenger_list = self._booking_passengers()
        preferences = self._booking_preferences()
        self.append_log(f"[下单] 开始提交 {date_s} {train_code} {ticket_type} {seat}")
        client = self.book_client

        def worker():
            try:
                fc = client.station_code(from_s)
                tc = client.station_code(to_s)
                trains = client.query(date_s, fc, tc, purpose_codes=purpose)
                target = next((t for t in trains if t.code.upper() == train_code.upper()), None)
                if not target:
                    raise RuntimeError(f"当前查询中未找到车次 {train_code}")
                order_id = client.book(
                    date_s, target, seat, passenger_name, passenger_id, purpose_codes=purpose,
                    passengers=passenger_list,
                    preferences=preferences,
                )
                self.post(self._on_order_success, order_id)
            except Exception as exc:
                self.post(self.append_log, f"[下单] 失败: {exc}")
                self.post(lambda: messagebox.showerror("下单失败", str(exc), parent=self))
            finally:
                self.post(self._stop_activity)

        self._start_activity()
        threading.Thread(target=worker, daemon=True).start()

    # ------------------------------------------------------------------
    # 设置页
    # ------------------------------------------------------------------
    def _build_settings_tab(self) -> None:
        tab = self.settings_tab
        self.s_console = tk.BooleanVar(value=True)
        self.s_ding_webhook = tk.StringVar()
        self.s_ding_secret = tk.StringVar()
        self.s_wecom_webhook = tk.StringVar()
        self.s_serverchan = tk.StringVar()
        self.s_smtp_host = tk.StringVar()
        self.s_smtp_port = tk.StringVar(value="465")
        self.s_smtp_user = tk.StringVar()
        self.s_smtp_pass = tk.StringVar()
        self.s_smtp_to = tk.StringVar()
        self.s_smtp_ssl = tk.BooleanVar(value=True)
        self.s_webhook_url = tk.StringVar()

        columns = ttk.Frame(tab)
        columns.pack(fill="x")
        left = ttk.LabelFrame(columns, text="即时消息推送", padding=12)
        left.pack(side="left", fill="both", expand=True, padx=(0, 6))
        right = ttk.LabelFrame(columns, text="邮件与自定义 Webhook", padding=12)
        right.pack(side="left", fill="both", expand=True, padx=(6, 0))

        ttk.Checkbutton(left, text="控制台/日志打印通知", variable=self.s_console).grid(
            row=0, column=0, columnspan=2, sticky="w", pady=(0, 8)
        )
        ttk.Label(left, text="钉钉 Webhook").grid(row=1, column=0, sticky="e", padx=(0, 6), pady=4)
        ttk.Entry(left, textvariable=self.s_ding_webhook, width=44).grid(row=1, column=1, sticky="ew", pady=4)
        ttk.Label(left, text="钉钉加签 Secret").grid(row=2, column=0, sticky="e", padx=(0, 6), pady=4)
        ttk.Entry(left, textvariable=self.s_ding_secret, width=44).grid(row=2, column=1, sticky="ew", pady=4)
        ttk.Label(left, text="企业微信 Webhook").grid(row=3, column=0, sticky="e", padx=(0, 6), pady=4)
        ttk.Entry(left, textvariable=self.s_wecom_webhook, width=44).grid(row=3, column=1, sticky="ew", pady=4)
        ttk.Label(left, text="Server酱 SendKey").grid(row=4, column=0, sticky="e", padx=(0, 6), pady=4)
        ttk.Entry(left, textvariable=self.s_serverchan, width=44).grid(row=4, column=1, sticky="ew", pady=4)
        left.columnconfigure(1, weight=1)

        ttk.Label(right, text="SMTP 主机").grid(row=0, column=0, sticky="e", padx=(0, 6), pady=4)
        host_row = ttk.Frame(right)
        host_row.grid(row=0, column=1, sticky="ew", pady=4)
        ttk.Entry(host_row, textvariable=self.s_smtp_host, width=26).pack(side="left")
        ttk.Label(host_row, text="端口").pack(side="left", padx=(8, 4))
        ttk.Entry(host_row, textvariable=self.s_smtp_port, width=6).pack(side="left")
        ttk.Label(right, text="SMTP 用户").grid(row=1, column=0, sticky="e", padx=(0, 6), pady=4)
        ttk.Entry(right, textvariable=self.s_smtp_user, width=44).grid(row=1, column=1, sticky="ew", pady=4)
        ttk.Label(right, text="授权码/密码").grid(row=2, column=0, sticky="e", padx=(0, 6), pady=4)
        ttk.Entry(right, textvariable=self.s_smtp_pass, width=44, show="*").grid(row=2, column=1, sticky="ew", pady=4)
        ttk.Label(right, text="邮件收件人").grid(row=3, column=0, sticky="e", padx=(0, 6), pady=4)
        ttk.Entry(right, textvariable=self.s_smtp_to, width=44).grid(row=3, column=1, sticky="ew", pady=4)
        ttk.Checkbutton(right, text="SMTP 使用 SSL", variable=self.s_smtp_ssl).grid(
            row=4, column=1, sticky="w", pady=(2, 4)
        )
        ttk.Label(right, text="自定义 Webhook").grid(row=5, column=0, sticky="e", padx=(0, 6), pady=4)
        ttk.Entry(right, textvariable=self.s_webhook_url, width=44).grid(row=5, column=1, sticky="ew", pady=4)
        right.columnconfigure(1, weight=1)

        btn_frame = ttk.Frame(tab)
        btn_frame.pack(fill="x", pady=(10, 0))
        ttk.Button(btn_frame, text="保存设置", style="Accent.TButton", command=self.save_settings).pack(side="left")
        ttk.Button(btn_frame, text="发送测试通知", command=self.test_notify).pack(side="left", padx=8)

        ttk.Label(
            tab,
            justify="left",
            style="Muted.TLabel",
            text="提示：配置保存在 config.json；钉钉加签需同时填 Webhook 与 Secret；"
                 "Server酱填 SendKey；邮件用 SMTP 授权码；命中会弹窗、响铃并推送到已配置渠道。",
        ).pack(anchor="w", pady=(10, 0))

    def _load_settings_into_ui(self) -> None:
        notify = self.config_data.get("notify") or {}
        self.s_console.set(bool(notify.get("console", True)))
        ding = notify.get("dingtalk") or {}
        self.s_ding_webhook.set(ding.get("webhook", "") or "")
        self.s_ding_secret.set(ding.get("secret", "") or "")
        self.s_wecom_webhook.set((notify.get("wecom") or {}).get("webhook", "") or "")
        self.s_serverchan.set((notify.get("serverchan") or {}).get("sendkey", "") or "")
        smtp = notify.get("smtp") or {}
        self.s_smtp_host.set(smtp.get("host", "") or "")
        self.s_smtp_port.set(str(smtp.get("port", 465)))
        self.s_smtp_user.set(smtp.get("user", "") or "")
        self.s_smtp_pass.set(smtp.get("password", "") or "")
        self.s_smtp_to.set(smtp.get("to", "") or "")
        self.s_smtp_ssl.set(bool(smtp.get("ssl", True)))
        self.s_webhook_url.set((notify.get("webhook") or {}).get("url", "") or "")

    def _collect_settings(self) -> dict:
        try:
            port = int(self.s_smtp_port.get().strip() or 465)
        except ValueError:
            port = 465
        existing_extra = ((self.config_data.get("notify") or {}).get("webhook") or {}).get("extra", {})
        return {
            "console": self.s_console.get(),
            "dingtalk": {
                "webhook": self.s_ding_webhook.get().strip(),
                "secret": self.s_ding_secret.get().strip(),
            },
            "wecom": {"webhook": self.s_wecom_webhook.get().strip()},
            "serverchan": {"sendkey": self.s_serverchan.get().strip()},
            "smtp": {
                "host": self.s_smtp_host.get().strip(),
                "port": port,
                "user": self.s_smtp_user.get().strip(),
                "password": self.s_smtp_pass.get(),
                "to": self.s_smtp_to.get().strip(),
                "ssl": self.s_smtp_ssl.get(),
            },
            "webhook": {"url": self.s_webhook_url.get().strip(), "extra": existing_extra},
        }

    def save_settings(self) -> bool:
        try:
            self.config_data["notify"] = self._collect_settings()
            if hasattr(self, "t_seats"):
                self.config_data["ui_state"] = self._collect_ui_state()
            CONFIG_PATH.write_text(
                json.dumps(self.config_data, ensure_ascii=False, indent=2), encoding="utf-8"
            )
            self.append_log("设置已保存到 config.json")
            self.show_toast("设置已保存", "配置已写入 config.json", kind="success", duration=2600)
            return True
        except Exception as exc:
            messagebox.showerror("保存失败", str(exc))
            return False

    def test_notify(self) -> None:
        notify_cfg = self._collect_settings()
        self.config_data["notify"] = notify_cfg
        def worker():
            try:
                th.Notifier(notify_cfg).send(
                    "TicketHunter 测试通知", "这是一条来自 TicketHunter 图形界面的测试消息。"
                )
                self.post(self.append_log, "测试通知已发送（仅填写的渠道会收到）")
            except Exception as exc:
                self.post(self.append_log, f"测试通知发送失败: {exc}")

        threading.Thread(target=worker, daemon=True).start()

    # ------------------------------------------------------------------
    # 其他
    # ------------------------------------------------------------------
    def _valid_date(self, value: str) -> bool:
        try:
            datetime.strptime(value, "%Y-%m-%d")
            return True
        except ValueError:
            return False

    def _valid_time(self, value: str) -> bool:
        try:
            hh, mm = value.strip().split(":")
            h, m = int(hh), int(mm)
            return 0 <= h <= 23 and 0 <= m <= 59
        except Exception:
            return False

    def _check_train_date(self, date_s: str) -> bool:
        """火车日期校验：不能早于今天；超出 15 天常规预售期时给出提示并允许用户选择是否继续。"""
        try:
            target = datetime.strptime(date_s, "%Y-%m-%d").date()
        except ValueError:
            messagebox.showerror("日期错误", "日期格式应为 YYYY-MM-DD", parent=self)
            return False
        today = date_cls.today()
        if target < today:
            messagebox.showerror("日期错误", "火车日期不能早于今天。", parent=self)
            return False
        days = (target - today).days
        if days > 14:
            try:
                info = th.train_presale_info(date_s)
                sale_text = info["sale_date"].strftime("%Y-%m-%d")
            except Exception:
                sale_text = "—"
            return messagebox.askyesno(
                "可能超出预售期",
                f"12306 火车票通常只预售 15 天（含当天）。\n"
                f"{date_s} 距今 {days} 天，已超出常规预售期，预计 {sale_text} 开售。\n\n"
                "仍要尝试查询吗？（学生票等特殊时期预售期可能更长）\n\n"
                "提示：如果想等开售自动监控/预抢，可在「火车/高铁」页勾选「预售监控预抢」后点「加入监控」。",
                parent=self,
            )
        return True

    # ------------------------------------------------------------------
    # 智能方案页
    # ------------------------------------------------------------------
    def _build_plan_tab(self) -> None:
        tab = self.plan_tab
        default_date = (date_cls.today() + timedelta(days=1)).strftime("%Y-%m-%d")
        self.p_from = tk.StringVar(value="北京")
        self.p_to = tk.StringVar(value="上海")
        self.p_date = tk.StringVar(value=default_date)
        self.p_seat = tk.StringVar(value="二等座")
        self.p_ticket_type = tk.StringVar(value="成人票")
        self.p_status = tk.StringVar(
            value="只填出发地、目的地、日期；未开售时自动给出参考班次，可直接预约抢票"
        )
        ttk.Label(
            tab,
            text="只输入乘车需求，生成直达火车方案；选中一行后直接点『抢票所选方案』。"
                 "目标日期未开售时，会用当前可售日期的同区间班次作为参考，并自动创建预售抢票任务。",
            wraplength=1100, justify="left", foreground="#334155",
        ).pack(anchor="w", pady=(0, 6))
        cond = ttk.LabelFrame(tab, text="乘车需求", padding=10)
        cond.pack(fill="x")
        self._entry_row(
            cond,
            [
                ("出发地", self.p_from, 12),
                ("目的地", self.p_to, 12),
                ("日期", self.p_date, 12, "date"),
                ("席别", self.p_seat, 10, "combo", tuple(th.SEAT_CODES.keys())),
                ("票种", self.p_ticket_type, 8, "combo", th.TRAIN_TICKET_TYPES),
            ],
            row=0,
        )
        btn_frame = ttk.Frame(tab)
        btn_frame.pack(fill="x", pady=(8, 0))
        self.plan_query_btn = ttk.Button(
            btn_frame, text="生成方案", style="Accent.TButton", command=self.query_plans
        )
        self.plan_query_btn.pack(side="left")
        ttk.Button(
            btn_frame, text="抢票所选方案", style="Accent.TButton",
            command=lambda: self.grab_plan(auto_book=True)
        ).pack(side="left", padx=8)
        ttk.Button(
            btn_frame, text="仅监控所选方案", command=lambda: self.grab_plan(auto_book=False)
        ).pack(side="left")
        ttk.Label(btn_frame, textvariable=self.p_status).pack(side="right")

        cols = ["rank", "code", "from", "dep", "to", "arr", "dur", "seat", "avail", "price", "state"]
        widths = [44, 84, 96, 86, 96, 86, 66, 80, 80, 80, 70]
        self.plan_tree = self._tree_with_scroll(tab, cols, widths)
        for col, title in zip(
            cols,
            ["序号", "车次", "出发站", "出发", "到达站", "到达", "历时", "席别",
             "余票", "参考价", "状态"],
        ):
            self.plan_tree.heading(col, text=title)
        self.plan_tree.bind("<Button-3>", self._plan_context_menu)

    def _plan_context_menu(self, event) -> None:
        row = self.plan_tree.identify_row(event.y)
        if row:
            self.plan_tree.selection_set(row)
            self.plan_tree.focus(row)
        menu = tk.Menu(self, tearoff=0)
        menu.add_command(label="抢票此方案", command=lambda: self.grab_plan(auto_book=True))
        menu.add_command(label="仅监控此方案", command=lambda: self.grab_plan(auto_book=False))
        try:
            menu.tk_popup(event.x_root, event.y_root)
        finally:
            try:
                menu.grab_release()
            except Exception:
                pass

    def query_plans(self) -> None:
        if self.plan_query_thread and self.plan_query_thread.is_alive():
            return
        date_s = self.p_date.get().strip()
        if not self._valid_date(date_s):
            messagebox.showerror("日期错误", "日期格式应为 YYYY-MM-DD", parent=self)
            return
        from_s, to_s = self.p_from.get().strip(), self.p_to.get().strip()
        if not from_s or not to_s:
            messagebox.showerror("条件错误", "请填写出发地和目的地", parent=self)
            return
        if from_s == to_s:
            messagebox.showerror("条件错误", "出发地和目的地不能相同", parent=self)
            return
        try:
            if datetime.strptime(date_s, "%Y-%m-%d").date() < date_cls.today():
                messagebox.showerror("日期错误", "日期不能早于今天", parent=self)
                return
        except ValueError:
            return
        seat = self.p_seat.get()
        ticket_type = self.p_ticket_type.get()
        purpose = th.TICKET_PURPOSE_CODES.get(ticket_type, "ADULT")
        self._start_activity()
        self.plan_query_btn.configure(state="disabled", text="正在生成方案")
        self.p_status.set("正在生成方案…")
        self.plan_rows.clear()
        for iid in self.plan_tree.get_children():
            self.plan_tree.delete(iid)
        self.append_log(f"[智能方案] 查询 {from_s}→{to_s} {date_s}，席别 {seat}")

        def worker() -> None:
            try:
                client = th.Train12306(stations_file=str(STATIONS_FILE))
                fc = client.station_code(from_s)
                tc = client.station_code(to_s)
                reference = False
                sale_time = ""
                proxy_used = ""
                try:
                    trains = client.query(date_s, fc, tc, purpose_codes=purpose)
                    for train in trains:
                        train.query_date = date_s
                except Exception as primary:
                    proxy_trains: list[th.Train] = []
                    for offset in (1, 2, 0):
                        proxy_date = (
                            date_cls.today() + timedelta(days=offset)
                        ).strftime("%Y-%m-%d")
                        try:
                            proxy_trains = client.query(
                                proxy_date, fc, tc, purpose_codes=purpose
                            )
                        except Exception:
                            proxy_trains = []
                            continue
                        if proxy_trains:
                            proxy_used = proxy_date
                            break
                    if not proxy_trains:
                        raise RuntimeError(
                            f"目标日期未查到班次（可能尚未开售），"
                            f"当前可售日期的参考班次也没有查到：{primary}"
                        ) from primary
                    reference = True
                    sale_time = th.infer_station_sale_hhmm(proxy_trains)
                    trains = proxy_trains
                    for train in trains:
                        train.query_date = date_s
                self.post(
                    self._render_plans, trains, seat, ticket_type, date_s,
                    from_s, to_s, reference, sale_time, proxy_used,
                )
            except Exception as exc:
                self.post(self._plan_failed, str(exc))
            finally:
                self.post(
                    lambda: self.plan_query_btn.configure(state="normal", text="生成方案")
                )
                self.post(self._stop_activity)

        self.plan_query_thread = threading.Thread(target=worker, daemon=True)
        self.plan_query_thread.start()

    def _plan_failed(self, message: str) -> None:
        self.p_status.set("生成方案失败")
        self.append_log(f"[智能方案] 生成方案失败: {message}")
        messagebox.showerror("生成方案失败", message, parent=self)

    def _render_plans(
        self, trains: list[th.Train], seat: str, ticket_type: str, date_s: str,
        from_s: str, to_s: str, reference: bool, sale_time: str, proxy_used: str,
    ) -> None:
        self.plan_rows.clear()
        for iid in self.plan_tree.get_children():
            self.plan_tree.delete(iid)
        self.plan_reference = bool(reference)
        self.plan_sale_time = sale_time
        self.plan_query = {
            "date": date_s, "from": from_s, "to": to_s,
            "seat": seat, "ticket_type": ticket_type,
            "reference": bool(reference), "sale_time": sale_time,
            "proxy_used": proxy_used,
        }
        trains.sort(key=lambda t: (t.start_time, t.code))
        for idx, train in enumerate(trains):
            raw = train.seats.get(seat, "")
            price = train.price_for(seat, ticket_type)
            if reference:
                state_text = "参考"
            elif th.is_waitlist_status(raw):
                state_text = "候补"
            elif th.availability_ok(raw, allow_waitlist=True, min_count=1):
                state_text = "可抢"
            else:
                state_text = "无票"
            values = [
                idx + 1,
                train.code,
                train.from_station,
                train.start_time,
                train.to_station,
                train.arrive_time,
                train.duration,
                seat,
                raw or "—",
                f"¥{price:g}" if price is not None else "—",
                state_text,
            ]
            iid = self.plan_tree.insert(
                "", "end", values=values, tags=("odd" if idx % 2 else "even",)
            )
            self.plan_rows[iid] = {
                "train": train,
                "code": train.code,
                "date": date_s,
                "from_city": from_s,
                "to_city": to_s,
                "seat": seat,
                "ticket_type": ticket_type,
                "reference": bool(reference),
                "sale_time": sale_time,
                "proxy_used": proxy_used,
            }
        if not trains:
            self.p_status.set(
                "未查到直达班次（可尝试更换席别，或到「多段路线」查询中转方案）"
            )
            self.append_log("[智能方案] 未查到直达班次")
            return
        children = self.plan_tree.get_children()
        self.plan_tree.selection_set(children[0])
        self.plan_tree.focus(children[0])
        if reference:
            extra = f"（参考自 {proxy_used} 的同区间班次）" if proxy_used else ""
            self.p_status.set(
                f"参考方案 {len(trains)} 个：目标日期尚未开售{extra}，"
                "可直接点『抢票所选方案』创建预售抢票任务"
            )
            self.append_log(
                f"[智能方案] 目标日期尚未开售，使用当前可售日期的参考班次"
                f"{' ' + proxy_used if proxy_used else ''}；"
                f"起售时间{'约 ' + sale_time if sale_time else '未识别'}。"
            )
        else:
            self.p_status.set(
                f"目标日期可查 {len(trains)} 个方案；选中后点『抢票所选方案』"
            )
            self.append_log(f"[智能方案] 目标日期查到 {len(trains)} 个直达方案")

    def grab_plan(self, auto_book: bool = True) -> None:
        selection = self.plan_tree.selection()
        if not selection:
            messagebox.showinfo("提示", "请先在方案列表中选择一行。", parent=self)
            return
        plan = self.plan_rows.get(selection[0])
        if not plan:
            messagebox.showinfo("提示", "选中的方案已失效，请重新生成方案。", parent=self)
            return
        if auto_book:
            reason = self._auto_book_ready_reason()
            if reason:
                messagebox.showwarning("自动下单条件未满足", reason, parent=self)
                try:
                    self.notebook.select(self.book_tab)
                except Exception:
                    pass
                return
        sale_time = plan["sale_time"] if plan["reference"] else ""
        settings = {
            "date": plan["date"],
            "from": plan["from_city"],
            "to": plan["to_city"],
            "seats": [plan["seat"]],
            "ticket_type": plan["ticket_type"],
            "presale_wait": bool(plan["reference"]),
            "auto_book": bool(auto_book),
            "sale_time": sale_time,
            "sale_advance": 0,
            "interval": 5,
            "sale_burst": True,
            "train_kind": "全部",
            "trains": [plan["code"]],
            "depart_after": "",
            "depart_before": "",
        }
        if plan["reference"] and not sale_time:
            self.append_log(
                "[智能方案] 未识别起售时间，抢票任务将按开售日 00:00 等待，请留意实际起售时间"
            )
        added = self.add_train_task(
            dates=[plan["date"]],
            auto_book_override=bool(auto_book),
            presale_wait_override=bool(plan["reference"]),
            start_monitor_after=True,
            smart=True,
            form_settings=settings,
            sale_time_override=sale_time,
        )
        if added:
            self.append_log(
                f"[智能方案] 已对 {plan['code']} {plan['date']} {plan['seat']} "
                f"{'创建自动下单任务' if auto_book else '创建监控任务'}"
                f"{'（目标日期未开售，等待预售）' if plan['reference'] else ''}"
            )

    def _on_close(self) -> None:
        if self.monitor_thread and self.monitor_thread.is_alive():
            if not messagebox.askyesno("退出", "监控仍在运行，确定退出吗？"):
                return
        self._closing = True
        self.monitor_stop.set()
        try:
            self.save_config()
        except Exception:
            pass
        self.destroy()


def main() -> int:
    try:
        th._reconfigure_stdout()
    except Exception:
        pass
    if "--selftest" in sys.argv:
        # 供打包后验证第三方库字节码/资源仍可导入；不创建窗口、不联网。
        out = Path(
            os.environ.get("TICKETHUNTER_SELFTEST_OUT")
            or Path(sys.executable).with_name("tickethunter_selftest.txt")
        )
        try:
            import selenium  # noqa: F401
            import requests  # noqa: F401
            from selenium import webdriver  # noqa: F401
            from selenium.webdriver.edge.options import Options as EdgeOptions
            from selenium.webdriver.chrome.options import Options as ChromeOptions
            import tickethunter_widgets  # noqa: F401
            EdgeOptions()
            ChromeOptions()
        except Exception as exc:
            try:
                out.write_text(f"FAIL {exc!r}", encoding="utf-8")
            except OSError:
                pass
            return 1
        out.write_text("ok", encoding="utf-8")
        return 0
    try:
        app = TicketHunterApp()
    except Exception as exc:
        messagebox.showerror("启动失败", f"TicketHunter 启动失败：{exc}")
        raise
    app.mainloop()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
