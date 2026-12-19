#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""用 PyInstaller 把图形界面打包成 Windows 便携版目录（推荐，启动快、无需临时解包）。

用法（在项目目录执行）：
    python -m pip install -r requirements-dev.txt
    python build_exe.py

产物：
    dist/TicketHunter/TicketHunter.exe
    dist/TicketHunter/_internal/          （运行时依赖，勿删）
    dist/TicketHunter/_selenium_cache/    （随附 Edge 驱动缓存，便于首次查询机票）

如果只想要单文件：把 ONEDIR 改为 False 并在脚本中把 --onedir 改成 --onefile；
但在某些受限制的权限/沙箱环境里单文件解包会失败（Could not create temporary directory）。
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
ONEDIR = True

# GitHub Actions 的 Windows runner 默认可能是 cp1252；统一 UTF-8 避免中文 print 崩溃。
try:
    sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    sys.stderr.reconfigure(encoding="utf-8", errors="replace")
except Exception:
    pass


def main() -> int:
    try:
        import PyInstaller  # noqa: F401
    except Exception:
        print("未安装 PyInstaller，请先执行：python -m pip install -r requirements-dev.txt")
        return 1

    sep = os.pathsep
    args: list[str] = [
        str(ROOT / "tickethunter_gui.py"),
        "--name", "TicketHunter",
        "--windowed",
        "--onedir" if ONEDIR else "--onefile",
        "--noconfirm",
        "--clean",
        "--collect-all", "requests",
        "--collect-all", "selenium",
    ]

    deps = ROOT / "_deps"
    if deps.is_dir():
        args += ["--paths", str(deps)]

    for filename in ("stations.json", "icon.png", "check_on.png", "check_off.png"):
        src = ROOT / filename
        if src.exists():
            args += ["--add-data", f"{src}{sep}."]

    icon = ROOT / "icon.ico"
    if icon.exists():
        args += ["--icon", str(icon)]

    env = os.environ.copy()
    if deps.is_dir():
        env["PYTHONPATH"] = str(deps) + (sep + env["PYTHONPATH"] if env.get("PYTHONPATH") else "")

    print("开始打包 TicketHunter …")
    dist = ROOT / "dist"
    artifacts = [dist / "TicketHunter", dist / "TicketHunter.exe"]
    if ONEDIR:
        # 清理旧版单文件构建留在 dist 根目录的附属文件，避免与新目录混淆
        artifacts += [dist / "_selenium_cache", dist / "README.md", dist / "config.example.json"]
    for path in artifacts:
        if path.is_dir():
            shutil.rmtree(path, ignore_errors=True)
        elif path.is_file():
            try:
                path.unlink()
            except OSError:
                pass
    code = subprocess.call([sys.executable, "-m", "PyInstaller", *args], cwd=str(ROOT), env=env)
    if code != 0:
        print("PyInstaller 打包失败")
        return code

    out_dir = dist / "TicketHunter" if ONEDIR else dist
    cache = ROOT / "_selenium_cache"
    if cache.is_dir():
        # 只带驱动和元数据；profiles/tmp 可能含浏览器缓存或调试日志，不能进发行包。
        shutil.copytree(
            cache, out_dir / "_selenium_cache", dirs_exist_ok=True,
            ignore=shutil.ignore_patterns("profiles", "tmp"),
        )
        # Selenium Manager 缓存可能保留多个驱动版本；只带当前版本，避免发行包翻倍。
        cache_out = out_dir / "_selenium_cache"
        metadata_path = cache_out / "se-metadata.json"
        current_driver = ""
        metadata: dict = {}
        if metadata_path.exists():
            try:
                metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
                drivers = metadata.get("drivers") or []
                if drivers and isinstance(drivers[0], dict):
                    current_driver = str(drivers[0].get("driver_version") or "")
            except Exception:
                metadata = {}
        driver_root = cache_out / "msedgedriver" / "win64"
        if current_driver and driver_root.is_dir():
            for version_dir in driver_root.iterdir():
                if version_dir.is_dir() and version_dir.name != current_driver:
                    shutil.rmtree(version_dir, ignore_errors=True)
            assets = metadata.get("cached_assets")
            if isinstance(assets, list):
                metadata["cached_assets"] = [
                    item for item in assets
                    if isinstance(item, dict)
                    and str(item.get("asset_name") or "") == "msedgedriver"
                    and str(item.get("asset_version") or "") == current_driver
                ]
                try:
                    metadata_path.write_text(
                        json.dumps(metadata, ensure_ascii=False, indent=2),
                        encoding="utf-8",
                    )
                except OSError:
                    pass
    for filename in ("README.md", "config.example.json", "LICENSE"):
        src = ROOT / filename
        if src.exists():
            shutil.copy2(src, out_dir / filename)

    if ONEDIR:
        # PyInstaller 的 --collect-all 会把第三方库的 .py 源码一起复制进
        # _internal；运行时实际使用 PYZ 字节码。这里移除这批源码以缩小包体。
        internal = out_dir / "_internal"
        removed = 0
        if internal.is_dir():
            for src_py in list(internal.rglob("*.py")) + list(internal.rglob("*.pyi")):
                try:
                    src_py.unlink()
                    removed += 1
                except OSError:
                    pass
        if removed:
            print(f"已移除 {removed} 个第三方 .py/.pyi 源码文件（运行时使用打包字节码）")
        remaining_src = list(out_dir.rglob("*.py")) + list(out_dir.rglob("*.pyi"))
        if remaining_src:
            print(f"错误：安装包内仍发现 {len(remaining_src)} 个 .py/.pyi 源文件，停止发布。")
            for path in remaining_src[:20]:
                print(f"  - {path.relative_to(out_dir)}")
            return 1

    exe = out_dir / "TicketHunter.exe"
    if exe.exists():
        print(f"打包完成：{exe}")
        if ONEDIR:
            print("请保持 TicketHunter 文件夹完整（包含 _internal），不要只复制 exe。")
        print("提示：config.json / tickethunter_state.json 会保存在 EXE 同目录；")
        print("      请把整个输出目录放在有写入权限的位置运行。")
        return 0
    print("打包结束，但未找到 TicketHunter.exe")
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
