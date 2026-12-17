@echo off
chcp 65001 >nul
cd /d "%~dp0"
where pythonw >nul 2>nul
if errorlevel 1 (
    python "tickethunter_gui.py"
) else (
    start "" pythonw "tickethunter_gui.py"
)
