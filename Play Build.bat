@echo off
rem Starts a small local web server for Build and opens it in your browser.
rem Close this window to stop the server.
cd /d "%~dp0"
start "" http://127.0.0.1:8770/
"E:\Python\python.exe" -m http.server 8770 --bind 127.0.0.1
