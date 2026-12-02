@echo off
cd /d "%~dp0"
start "" cmd /c npm.cmd start
timeout /t 1 /nobreak >nul
start "" cmd /c npm.cmd start
