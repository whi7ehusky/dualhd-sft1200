#!/bin/sh
set -e

echo "=== Installing DualHD + RTL-SDR Server for GL-SFT1200 ==="
mkdir -p /etc/dualhd
cp ./dualhd-server /usr/bin/dualhd-server
chmod +x /usr/bin/dualhd-server

cp ./dualhd-server.init /etc/init.d/dualhd-server
chmod +x /etc/init.d/dualhd-server

cp ./rtltcp-server.init /etc/init.d/rtltcp-server
chmod +x /etc/init.d/rtltcp-server

echo "=== Installing rtl-sdr (rtl_tcp / rtl_fm) via opkg ==="
if [ ! -x /usr/bin/rtl_tcp ]; then
    opkg update && opkg install rtl-sdr || echo "WARN: rtl-sdr install failed — check internet connection."
fi

/etc/init.d/dualhd-server enable
/etc/init.d/dualhd-server restart

if [ -x /usr/bin/rtl_tcp ]; then
    /etc/init.d/rtltcp-server enable
    /etc/init.d/rtltcp-server restart
fi

echo ""
echo "DONE!"
echo "  TV Web Remote : http://192.168.8.1:8080/"
echo "  Live MPEG-TS  : http://192.168.8.1:8080/live.ts"
echo "  M3U Playlist  : http://192.168.8.1:8080/playlist.m3u"
echo "  RTL-SDR TCP   : 192.168.8.1:1234"
echo ""
echo "Remember: upload your own dvb-tuner-si2157-a30-01.fw via the web UI"
echo "or copy it to /etc/dualhd/dvb-tuner-si2157-a30-01.fw"
