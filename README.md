# DualHD + RTL-SDR Server for GL.iNet GL-SFT1200 (Opal)

Turn your **GL.iNet GL-SFT1200 (firmware 4.8.3, OpenWrt 18.06, `mipsel-musl` soft-float)** into a tiny wireless **ATSC 1.0 TV tuner server** and **RTL-SDR `rtl_tcp` server** — no kernel drivers, no transcoding, no root apps needed on your phone!

> **IMPORTANT — Required Firmware Is NOT Included**
>
> The Hauppauge WinTV-dualHD ATSC tuner requires **`dvb-tuner-si2157-a30-01.fw`** (11,645 bytes). It is **not** bundled here for licensing reasons. You can easily find it on [Google](https://www.google.com/search?q=dvb-tuner-si2157-a30-01.fw) or [DuckDuckGo](https://duckduckgo.com/?q=dvb-tuner-si2157-a30-01.fw) (GitHub is usually a safe and best bet), then upload it once from the router web page (`http://192.168.8.1:8088`).

---

## Hardware Verified On
- **Router:** GL.iNet **GL-SFT1200 (Opal)** on firmware **4.8.3** (`mips_siflower`, `mips32r2`, `musl 1.1.20`, soft-float)
- **TV Tuner:** **Hauppauge WinTV-dualHD ATSC Model 01595** (`2040:826D` bulk mode)
- **SDR Dongle:** **RTL-SDR** (`0BDA:2838 RTL2838UHIDIR`)
- **Power tip:** Use a **powered USB 2.0 hub** when plugging in both dongles at once.

---

## Quick Setup (Zero PC Needed to Build!)

1. **Create a GitHub repo**, upload the contents of this ZIP, and wait ~2 minutes for **Actions** to cross-compile the static `mipsel-linux-muslsf` binary and publish **`dualhd-sft1200.tar.gz`** under **Releases**.
2. **Download & install on the router** (via SSH):
   ```sh
   ssh root@192.168.8.1
   cd /tmp
   wget -O dualhd-sft1200.tar.gz "<YOUR_RELEASE_URL>/dualhd-sft1200.tar.gz"
   mkdir -p dualhd && tar -xzf dualhd-sft1200.tar.gz -C dualhd
   cd dualhd && sh install.sh
   ```
3. **Upload your firmware once:** open **`http://192.168.8.1:8088/`** in any browser on your Wi-Fi and upload `dvb-tuner-si2157-a30-01.fw`.
4. **Watch TV & Listen to SDR:**
   - **Web Remote:** `http://192.168.8.1:8088/`
   - **VLC / Jellyfin / Plex M3U:** `http://192.168.8.1:8088/playlist.m3u`
   - **Direct MPEG-TS:** `http://192.168.8.1:8088/live.ts`
   - **DualHD Live Android (Remote Mode):** Settings → *Use Remote Router Mode* → `http://192.168.8.1:8088`
   - **RTL-SDR Android App:** connect `rtl_tcp` to **`192.168.8.1:1234`**

---

## Optional Cleanup (Frees RAM Without Touching OpenVPN or Routing)
```sh
opkg remove nodogsplash 2>/dev/null || true
/etc/init.d/sms_manager disable; /etc/init.d/sms_manager stop
/etc/init.d/smstools3 disable; /etc/init.d/smstools3 stop
```
*(Leaves GL.iNet UI, Wi-Fi, SSH, routing, and side-switch OpenVPN 100% untouched.)*

---

## API Endpoints
- `GET /status` — JSON status (USB, FW, lock, RF, SNR, RSSI, PID `0x0911` count, bitrate)
- `GET /tune?rf=29&label=WKOP` — tune ATSC 1.0 RF 2–36
- `GET /scan?start=2&end=36` — background RF channel scan (use `start=14&end=36` for fast UHF scan)
- `GET /scan/stop` — cancel running scan
- `GET /channels` — saved offline scanned channels JSON (`/etc/dualhd/channels.tsv`)
- `GET /stop` — stop streaming
- `GET /live.ts?rf=29&program=3` — raw 188-byte aligned MPEG-TS stream (auto-tunes `rf` if provided)
- `GET /playlist.m3u` — current channel M3U playlist with `url-tvg` offline EPG link (`?all=1` exports all saved channels)
- `GET /epg.xml` — 100% offline XMLTV program guide decoded from broadcast ATSC PSIP (`STT`, `MGT`, `EIT`, `ETT`)
- `POST /upload-fw` — raw binary firmware upload saved to `/etc/dualhd/dvb-tuner-si2157-a30-01.fw`

---

## AI Transparency, Author & License
Primarily AI-coded with **whi7ehusky** (`tpnntipline@gmail.com`) handling real-hardware testing and troubleshooting.
Licensed under **GNU GPLv3** (`https://www.gnu.org/licenses/gpl-3.0.txt`) — **no warranty**, use at your own risk.
