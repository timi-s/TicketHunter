#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""TicketHunter 可复用的 Tk 组件：日期面板、时间面板、日志与通知桥接。"""
from __future__ import annotations

import calendar
import logging
from datetime import date as date_cls, datetime, timedelta

import tkinter as tk
from tkinter import ttk

import tickethunter as th
from tickethunter_theme import (
    ACCENT, ACCENT_DARK, BG, BORDER, CARD, HEADER_BG, MUTED, TEXT,
)

_FLAT_HOVER_MAP = {
    BG: "#e2e8f0",
    "#0f172a": "#1e293b",
    "#1e293b": "#334155",
    "#334155": "#475569",
    ACCENT: "#3b82f6",
    ACCENT_DARK: "#2563eb",
    "#dc2626": "#ef4444",
}


def _bind_flat_hover(button, base_bg: str | None = None, hover_bg: str | None = None) -> None:
    """给 tk.Button（日历/时间面板、日志栏等）增加悬停高亮。"""
    try:
        normal = (base_bg or button.cget("bg")).lower()
    except Exception:
        return
    hover = (hover_bg or _FLAT_HOVER_MAP.get(normal) or "").lower()
    if not hover:
        return
    button.bind("<Enter>", lambda e, w=button, h=hover: w.configure(bg=h), add="+")
    button.bind("<Leave>", lambda e, w=button, b=normal: w.configure(bg=b), add="+")


def _apply_flat_hovers(root, skip=()) -> None:
    skip_ids = {id(w) for w in skip}
    stack = [root]
    while stack:
        current = stack.pop()
        for child in current.winfo_children():
            if isinstance(child, tk.Button) and id(child) not in skip_ids:
                _bind_flat_hover(child)
            stack.append(child)

_ACCENT_STOPS = ((37, 99, 235), (124, 58, 237), (6, 182, 212))


def _gradient_rgb(t: float) -> tuple[int, int, int]:
    t = t % 1.0
    pos = t * (len(_ACCENT_STOPS) - 1)
    idx = min(int(pos), len(_ACCENT_STOPS) - 2)
    frac = pos - idx
    r1, g1, b1 = _ACCENT_STOPS[idx]
    r2, g2, b2 = _ACCENT_STOPS[idx + 1]
    return (
        int(r1 + (r2 - r1) * frac),
        int(g1 + (g2 - g1) * frac),
        int(b1 + (b2 - b1) * frac),
    )


def _gradient_color(t: float) -> str:
    """在蓝→紫→青之间取渐变色，用于标题栏下的动态光带。"""
    r, g, b = _gradient_rgb(t)
    return "#%02x%02x%02x" % (r, g, b)


def _mix(c1: tuple[int, int, int], c2: tuple[int, int, int], f: float) -> str:
    return "#%02x%02x%02x" % tuple(
        max(0, min(255, int(a + (b - a) * f))) for a, b in zip(c1, c2)
    )


def _add_months(year: int, month: int, delta: int) -> tuple[int, int]:
    index = year * 12 + (month - 1) + delta
    return index // 12, index % 12 + 1


class CalendarPanel(tk.Frame):
    """内嵌在主窗口内的深色玻璃风格日历（不再作为独立弹窗跑到窗口外）。"""

    WEEKDAYS = ("一", "二", "三", "四", "五", "六", "日")
    BG = "#0f172a"
    PANEL = "#1e293b"
    TEXT = "#e2e8f0"
    MUTED = "#94a3b8"

    def __init__(self, master, var: tk.StringVar, anchor, on_close=None):
        super().__init__(master, bg=self.BG, highlightthickness=1, highlightbackground="#334155")
        self.app = master
        self.var = var
        self.anchor = anchor
        self.on_close = on_close
        self._today = date_cls.today()
        selected = self._parse(var.get()) or self._today
        self._year, self._month = selected.year, selected.month
        self._selected = selected
        self._closed = False
        self._root_click_bind = None
        self._root_escape_bind = None
        self._root_config_bind = None
        self._build()
        self.update_idletasks()
        self._position(animate=True)
        self.lift()
        self._root_click_bind = master.bind("<Button-1>", self._on_root_click, add="+")
        self._root_escape_bind = master.bind("<Escape>", self._on_escape, add="+")
        self._root_config_bind = master.bind("<Configure>", self._on_root_configure, add="+")

    def _parse(self, text: str):
        try:
            return datetime.strptime(text, "%Y-%m-%d").date()
        except Exception:
            return None

    def _position(self, animate: bool = False):
        try:
            self.update_idletasks()
            w = max(1, self.winfo_reqwidth())
            h = max(1, self.winfo_reqheight())
            root = self.app
            rx, ry = root.winfo_rootx(), root.winfo_rooty()
            rw = max(1, root.winfo_width())
            rh = max(1, root.winfo_height())
            ax = self.anchor.winfo_rootx() - rx
            ay = self.anchor.winfo_rooty() - ry
            x = ax
            y = ay + self.anchor.winfo_height() + 4
            x = max(6, min(x, rw - w - 6))
            if y + h > rh - 6:
                y = max(6, ay - h - 4)
            y = max(6, min(y, rh - h - 6))
            self.place(x=x, y=y, width=w, height=h)
            if animate:
                self._slide_in(y, 0, 5)
            self.lift()
        except Exception:
            pass

    def _slide_in(self, target_y: int, step: int, steps: int):
        try:
            if self._closed or not self.winfo_exists():
                return
            frac = min(1.0, step / max(1, steps))
            self.place_configure(y=int(target_y + 14 * (1.0 - frac)))
        except Exception:
            return
        if step < steps:
            self.after(14, lambda: self._slide_in(target_y, step + 1, steps))

    def _build(self):
        for child in self.winfo_children():
            child.destroy()
        header = tk.Frame(self, bg=self.BG)
        header.pack(fill="x", padx=10, pady=(10, 4))

        def nav(text, command, width=2):
            tk.Button(
                header, text=text, command=command, bg=self.PANEL, fg="#cbd5e1",
                activebackground="#334155", activeforeground="white", relief="flat", bd=0,
                cursor="hand2", font=("Microsoft YaHei UI", 9), width=width,
            ).pack(side="left", padx=1)

        nav("«", lambda: self._shift(year=-1))
        nav("‹", lambda: self._shift(month=-1))
        tk.Label(
            header, text=f"{self._year}年{self._month:02d}月", bg=self.BG, fg="#93c5fd",
            font=("Microsoft YaHei UI", 10, "bold"), width=10,
        ).pack(side="left", padx=6)
        nav("›", lambda: self._shift(month=1))
        nav("»", lambda: self._shift(year=1))
        tk.Button(
            header, text="今天", command=self._pick_today, bg=self.PANEL, fg="#cbd5e1",
            activebackground="#334155", activeforeground="white", relief="flat", bd=0,
            cursor="hand2", font=("Microsoft YaHei UI", 8), padx=6, pady=1,
        ).pack(side="right", padx=(4, 0))
        tk.Button(
            header, text="×", command=self.close, bg=self.PANEL, fg="#cbd5e1",
            activebackground="#dc2626", activeforeground="white", relief="flat", bd=0,
            cursor="hand2", font=("Microsoft YaHei UI", 9), width=2,
        ).pack(side="right", padx=2)

        week = tk.Frame(self, bg=self.BG)
        week.pack(fill="x", padx=10)
        for i, name in enumerate(self.WEEKDAYS):
            tk.Label(
                week, text=name, bg=self.BG, fg=self.MUTED, font=("Microsoft YaHei UI", 8), width=4,
            ).grid(row=0, column=i, pady=(0, 2), sticky="ew")
            week.columnconfigure(i, weight=1)

        grid = tk.Frame(self, bg=self.BG)
        grid.pack(padx=10, pady=(0, 6))
        for i in range(7):
            grid.columnconfigure(i, weight=1)
        weeks = calendar.Calendar(firstweekday=0).monthdatescalendar(self._year, self._month)
        for r, week_days in enumerate(weeks):
            for c, day in enumerate(week_days):
                if day.month != self._month:
                    tk.Label(grid, text="", bg=self.BG, width=4).grid(row=r, column=c, padx=2, pady=2)
                    continue
                if day < self._today:
                    tk.Label(
                        grid, text=str(day.day), bg=self.BG, fg="#475569",
                        font=("Microsoft YaHei UI", 9), width=4,
                    ).grid(row=r, column=c, padx=2, pady=2)
                    continue
                selected = day == self._selected
                today = day == self._today
                bg = ACCENT if selected else (self.PANEL if today else self.BG)
                fg = "#ffffff" if selected else ("#93c5fd" if today else self.TEXT)
                tk.Button(
                    grid, text=str(day.day), command=lambda d=day: self._pick(d),
                    bg=bg, fg=fg, activebackground=ACCENT_DARK, activeforeground="white",
                    relief="flat", bd=0, cursor="hand2", font=("Microsoft YaHei UI", 9), width=3,
                ).grid(row=r, column=c, padx=2, pady=2, sticky="ew")
        tk.Label(
            self, text="点击日期自动填入，Esc 关闭", bg=self.BG, fg="#64748b",
            font=("Microsoft YaHei UI", 8),
        ).pack(pady=(0, 8))
        _apply_flat_hovers(self)

    def _shift(self, year: int = 0, month: int = 0):
        self._year, self._month = _add_months(self._year, self._month, year * 12 + month)
        self._build()
        self.update_idletasks()
        self._position()

    def _pick(self, day):
        try:
            self.var.set(day.strftime("%Y-%m-%d"))
        except Exception:
            pass
        self.close()

    def _pick_today(self):
        self._pick(self._today)

    @staticmethod
    def _is_descendant(widget, ancestor) -> bool:
        w = widget
        while w is not None:
            if w == ancestor:
                return True
            w = getattr(w, "master", None)
        return False

    def _on_root_click(self, event):
        try:
            widget = event.widget
            if self._is_descendant(widget, self):
                return
            anchor_frame = getattr(self.anchor, "master", None)
            if widget is self.anchor or (
                anchor_frame is not None and self._is_descendant(widget, anchor_frame)
            ):
                return
            self.close()
        except Exception:
            pass

    def _on_escape(self, _event=None):
        self.close()
        return "break"

    def _on_root_configure(self, event):
        try:
            if event.widget is self.app:
                self.after(60, lambda: None if self._closed else self._position(False))
        except Exception:
            pass

    def close(self):
        if self._closed:
            return
        self._closed = True
        for seq, funcid in (
            ("<Button-1>", self._root_click_bind),
            ("<Escape>", self._root_escape_bind),
            ("<Configure>", self._root_config_bind),
        ):
            if funcid:
                try:
                    self.app.unbind(seq, funcid)
                except Exception:
                    pass
        self._root_click_bind = self._root_escape_bind = self._root_config_bind = None
        try:
            if self.on_close:
                self.on_close()
        except Exception:
            pass
        try:
            self.destroy()
        except Exception:
            pass


class TimePanel(tk.Frame):
    """窗口内时间选择面板：小时 0-23、分钟 0-59，输出 HH:MM。"""

    BG = "#0f172a"
    PANEL = "#1e293b"
    TEXT = "#e2e8f0"
    MUTED = "#94a3b8"

    def __init__(self, master, var: tk.StringVar, anchor, on_close=None):
        super().__init__(master, bg=self.BG, highlightthickness=1, highlightbackground="#334155")
        self.app = master
        self.var = var
        self.anchor = anchor
        self.on_close = on_close
        self.selected_hour: int | None = None
        self.selected_minute: int | None = None
        self._hover_hour: int | None = None
        self._hover_minute: int | None = None
        self._parse(var.get())
        self._closed = False
        self._root_click_bind = None
        self._root_escape_bind = None
        self._root_config_bind = None
        self._hour_btns: dict[int, tk.Button] = {}
        self._min_btns: dict[int, tk.Button] = {}
        self._build()
        self.update_idletasks()
        self._position(animate=True)
        self.lift()
        self._root_click_bind = master.bind("<Button-1>", self._on_root_click, add="+")
        self._root_escape_bind = master.bind("<Escape>", self._on_escape, add="+")
        self._root_config_bind = master.bind("<Configure>", self._on_root_configure, add="+")

    def _parse(self, text: str):
        try:
            hh, mm = text.strip().split(":")
            h, m = int(hh), int(mm)
            if 0 <= h <= 23 and 0 <= m <= 59:
                self.selected_hour, self.selected_minute = h, m
        except Exception:
            pass

    def _position(self, animate: bool = False):
        try:
            self.update_idletasks()
            w = max(1, self.winfo_reqwidth())
            h = max(1, self.winfo_reqheight())
            root = self.app
            rx, ry = root.winfo_rootx(), root.winfo_rooty()
            rw = max(1, root.winfo_width())
            rh = max(1, root.winfo_height())
            ax = self.anchor.winfo_rootx() - rx
            ay = self.anchor.winfo_rooty() - ry
            x = ax
            y = ay + self.anchor.winfo_height() + 4
            x = max(6, min(x, rw - w - 6))
            if y + h > rh - 6:
                y = max(6, ay - h - 4)
            y = max(6, min(y, rh - h - 6))
            self.place(x=x, y=y, width=w, height=h)
            if animate:
                self._slide_in(y, 0, 5)
            self.lift()
        except Exception:
            pass

    def _slide_in(self, target_y: int, step: int, steps: int):
        try:
            if self._closed or not self.winfo_exists():
                return
            frac = min(1.0, step / max(1, steps))
            self.place_configure(y=int(target_y + 14 * (1.0 - frac)))
        except Exception:
            return
        if step < steps:
            self.after(14, lambda: self._slide_in(target_y, step + 1, steps))

    def _build(self):
        header = tk.Frame(self, bg=self.BG)
        header.pack(fill="x", padx=10, pady=(10, 4))
        tk.Label(
            header, text="选择时间", bg=self.BG, fg="#93c5fd",
            font=("Microsoft YaHei UI", 10, "bold"),
        ).pack(side="left")
        tk.Button(
            header, text="×", command=self.close, bg=self.PANEL, fg="#cbd5e1",
            activebackground="#dc2626", activeforeground="white", relief="flat", bd=0,
            cursor="hand2", font=("Microsoft YaHei UI", 9), width=2,
        ).pack(side="right", padx=2)
        tk.Button(
            header, text="清除(不限)", command=self._clear, bg=self.PANEL, fg="#cbd5e1",
            activebackground="#334155", activeforeground="white", relief="flat", bd=0,
            cursor="hand2", font=("Microsoft YaHei UI", 8), padx=6, pady=1,
        ).pack(side="right", padx=4)

        body = tk.Frame(self, bg=self.BG)
        body.pack(padx=10, pady=(2, 4))
        hour_box = tk.Frame(body, bg=self.BG)
        hour_box.pack(side="left", anchor="n")
        tk.Label(
            hour_box, text="时", bg=self.BG, fg=self.MUTED, font=("Microsoft YaHei UI", 8),
        ).grid(row=0, column=0, columnspan=6, pady=(0, 2))
        for h in range(24):
            b = tk.Button(
                hour_box, text=f"{h:02d}", command=lambda hh=h: self._select_hour(hh),
                bg=self.BG, fg=self.TEXT, activebackground=ACCENT, activeforeground="white",
                relief="flat", bd=0, cursor="hand2", font=("Consolas", 9), width=3,
            )
            b.grid(row=1 + h // 6, column=h % 6, padx=2, pady=2)
            b.bind("<Enter>", lambda e, hh=h: self._set_hover_hour(hh), add="+")
            b.bind("<Leave>", lambda e, hh=h: self._clear_hover_hour(hh), add="+")
            self._hour_btns[h] = b

        minute_box = tk.Frame(body, bg=self.BG)
        minute_box.pack(side="left", anchor="n", padx=(18, 0))
        tk.Label(
            minute_box, text="分", bg=self.BG, fg=self.MUTED, font=("Microsoft YaHei UI", 8),
        ).grid(row=0, column=0, columnspan=10, pady=(0, 2))
        for m in range(60):
            b = tk.Button(
                minute_box, text=f"{m:02d}", command=lambda mm=m: self._select_minute(mm),
                bg=self.BG, fg=self.TEXT, activebackground=ACCENT, activeforeground="white",
                relief="flat", bd=0, cursor="hand2", font=("Consolas", 9), width=2,
            )
            b.grid(row=1 + m // 10, column=m % 10, padx=1, pady=2)
            b.bind("<Enter>", lambda e, mm=m: self._set_hover_minute(mm), add="+")
            b.bind("<Leave>", lambda e, mm=m: self._clear_hover_minute(mm), add="+")
            self._min_btns[m] = b

        quick = tk.Frame(self, bg=self.BG)
        quick.pack(fill="x", padx=10, pady=(0, 2))
        tk.Label(
            quick, text="快捷:", bg=self.BG, fg=self.MUTED, font=("Microsoft YaHei UI", 8),
        ).pack(side="left")
        for text in ("06:00", "08:00", "10:00", "12:00", "18:00", "20:00", "23:59"):
            tk.Button(
                quick, text=text, command=lambda t=text: self._quick_pick(t),
                bg=self.PANEL, fg="#cbd5e1", activebackground=ACCENT, activeforeground="white",
                relief="flat", bd=0, cursor="hand2", font=("Consolas", 8), padx=6, pady=2,
            ).pack(side="left", padx=2)

        footer = tk.Frame(self, bg=self.BG)
        footer.pack(fill="x", padx=10, pady=(2, 10))
        self._preview = tk.Label(
            footer, text="", bg=self.BG, fg="#e2e8f0",
            font=("Microsoft YaHei UI", 9, "bold"),
        )
        self._preview.pack(side="left")
        tk.Button(
            footer, text="取消", command=self.close, bg=self.PANEL, fg="#cbd5e1",
            activebackground="#334155", activeforeground="white", relief="flat", bd=0,
            cursor="hand2", font=("Microsoft YaHei UI", 9), padx=10, pady=2,
        ).pack(side="right", padx=(6, 0))
        tk.Button(
            footer, text="确定", command=self._confirm, bg=ACCENT, fg="white",
            activebackground=ACCENT_DARK, activeforeground="white", relief="flat", bd=0,
            cursor="hand2", font=("Microsoft YaHei UI", 9, "bold"), padx=12, pady=2,
        ).pack(side="right")
        _apply_flat_hovers(self, skip=list(self._hour_btns.values()) + list(self._min_btns.values()))
        self._refresh()

    def _refresh(self):
        for h, b in self._hour_btns.items():
            selected = h == self.selected_hour
            if selected:
                bg = "#3b82f6" if self._hover_hour == h else ACCENT
                fg = "white"
            else:
                bg = "#334155" if self._hover_hour == h else self.BG
                fg = self.TEXT
            b.configure(bg=bg, fg=fg)
        for m, b in self._min_btns.items():
            selected = m == self.selected_minute
            if selected:
                bg = "#3b82f6" if self._hover_minute == m else ACCENT
                fg = "white"
            else:
                bg = "#334155" if self._hover_minute == m else self.BG
                fg = self.TEXT
            b.configure(bg=bg, fg=fg)
        if self.selected_hour is None:
            text = "--:--"
        else:
            minute = self.selected_minute if self.selected_minute is not None else 0
            text = f"{self.selected_hour:02d}:{minute:02d}"
        try:
            self._preview.configure(text=f"已选：{text}")
        except Exception:
            pass

    def _set_hover_hour(self, h: int):
        self._hover_hour = h
        self._refresh()

    def _clear_hover_hour(self, h: int):
        if self._hover_hour == h:
            self._hover_hour = None
            self._refresh()

    def _set_hover_minute(self, m: int):
        self._hover_minute = m
        self._refresh()

    def _clear_hover_minute(self, m: int):
        if self._hover_minute == m:
            self._hover_minute = None
            self._refresh()

    def _select_hour(self, h: int):
        self.selected_hour = h
        if self.selected_minute is None:
            self.selected_minute = 0
        self._refresh()

    def _select_minute(self, m: int):
        self.selected_minute = m
        self._refresh()

    def _confirm(self):
        if self.selected_hour is None:
            try:
                self._preview.configure(text="请先选择小时")
            except Exception:
                pass
            return
        minute = self.selected_minute if self.selected_minute is not None else 0
        try:
            self.var.set(f"{self.selected_hour:02d}:{minute:02d}")
        except Exception:
            pass
        self.close()

    def _clear(self):
        try:
            self.var.set("")
        except Exception:
            pass
        self.close()

    def _quick_pick(self, text: str):
        try:
            self.var.set(text)
        except Exception:
            pass
        self.close()

    @staticmethod
    def _is_descendant(widget, ancestor) -> bool:
        w = widget
        while w is not None:
            if w == ancestor:
                return True
            w = getattr(w, "master", None)
        return False

    def _on_root_click(self, event):
        try:
            widget = event.widget
            if self._is_descendant(widget, self):
                return
            anchor_frame = getattr(self.anchor, "master", None)
            if widget is self.anchor or (
                anchor_frame is not None and self._is_descendant(widget, anchor_frame)
            ):
                return
            self.close()
        except Exception:
            pass

    def _on_escape(self, _event=None):
        self.close()
        return "break"

    def _on_root_configure(self, event):
        try:
            if event.widget is self.app:
                self.after(60, lambda: None if self._closed else self._position(False))
        except Exception:
            pass

    def close(self):
        if self._closed:
            return
        self._closed = True
        for seq, funcid in (
            ("<Button-1>", self._root_click_bind),
            ("<Escape>", self._root_escape_bind),
            ("<Configure>", self._root_config_bind),
        ):
            if funcid:
                try:
                    self.app.unbind(seq, funcid)
                except Exception:
                    pass
        try:
            if self.on_close:
                self.on_close()
        except Exception:
            pass
        try:
            self.destroy()
        except Exception:
            pass


class GuiLogHandler(logging.Handler):
    """把 tickethunter 模块的日志转发到界面日志区。"""

    def __init__(self, sink):
        super().__init__()
        self.sink = sink
        self.setFormatter(logging.Formatter("%(asctime)s %(levelname)s %(message)s", "%H:%M:%S"))

    def emit(self, record):
        try:
            self.sink(self.format(record))
        except Exception:
            pass


class GuiNotifier(th.Notifier):
    """在原有通知渠道之外，额外通知 GUI 弹窗。"""

    def __init__(self, cfg, on_notify):
        super().__init__(cfg)
        self.on_notify = on_notify

    def send(self, title: str, body: str = "") -> None:
        super().send(title, body)
        try:
            self.on_notify(title, body)
        except Exception:
            pass
