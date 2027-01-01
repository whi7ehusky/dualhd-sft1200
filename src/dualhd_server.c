/*
 * dualhd-server — Lightweight ATSC 1.0 TV streaming server for GL.iNet GL-SFT1200
 * Target: OpenWrt 18.06 / mipsel-linux-muslsf (mips32r2, soft-float, musl 1.1.20)
 * Hardware: Hauppauge WinTV-dualHD ATSC Model 01595 (USB 2040:826D bulk mode)
 *
 * Uses userspace libusb-1.0 directly — NO Linux kernel em28xx driver needed!
 * Reuses the exact hardware-verified EM28174 / LGDT3306A / Si2157 sequence
 * from DualHD Live Android.
 *
 * Author / Tester: whi7ehusky (tpnntipline@gmail.com)
 * AI Transparency: Primarily AI-coded with whi7ehusky doing hardware testing.
 * License: GNU GPLv3 — https://www.gnu.org/licenses/gpl-3.0.txt
 * NO WARRANTY: Use at your own risk.
 */

#define _GNU_SOURCE
#include <arpa/inet.h>
#include <ctype.h>
#include <errno.h>
#include <libusb-1.0/libusb.h>
#include <math.h>
#include <netinet/in.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>

#define DUALHD_VID       0x2040
#define DUALHD_PID_BULK  0x826D
#define DUALHD_PID_ISOC  0x026D
#define T0_DEMOD_ADDR    0x59
#define T0_TUNER_ADDR    0x60
#define T0_EP_IN         0x84

#define DEFAULT_PORT     8088
#define DEFAULT_FW_PATH  "/etc/dualhd/dvb-tuner-si2157-a30-01.fw"
#define MAX_CLIENTS      8
#define MAX_FW_SIZE      65536
#define USB_READ_SIZE    (512 * 8)  /* 4096 B: exact 8x512 USB 2.0 packets & 1 DMA page (fixes EOVERFLOW!) */
#define NUM_URBS         16         /* 16 queued URBs = 64 KB in-flight, zero FIFO gaps */
#define RING_SIZE        (188 * 8192) /* ~1.54 MB ring buffer (~650 ms cushion) */

/* ---- Global state ---- */
static volatile int g_running = 1;
static int g_port = DEFAULT_PORT;
static char g_fw_path[256] = DEFAULT_FW_PATH;

static pthread_mutex_t g_usb_lock = PTHREAD_MUTEX_INITIALIZER;
static libusb_context *g_usb_ctx = NULL;
static libusb_device_handle *g_dev = NULL;
static int g_usb_connected = 0;
static int g_fw_flashed = 0;
static char g_fw_rev[32] = "";

static uint8_t *g_fw_bytes = NULL;
static size_t g_fw_size = 0;

static volatile int g_streaming = 0;
static volatile int g_ts_hw_on = 0;
static volatile uint64_t g_ts_burst_until = 0;
static volatile uint64_t g_meta_until = 0;
static volatile uint64_t g_epg_until = 0;
static volatile int g_rf = 0;
static volatile uint64_t g_freq_hz = 0;
static volatile int g_locked = 0;
static volatile int g_rssi_dbm = -120;
static volatile double g_snr_db = 0.0;
static uint64_t g_pid0911_pkts = 0;
static uint64_t g_pid0911_last_ms = 0;
static uint64_t g_warn_hb_count = 0;
static uint64_t g_warn_hb_last_ms = 0;
static uint64_t g_warn_cmac_count = 0;
static char g_warn_recent[192] = "";
static volatile uint64_t g_bytes_total = 0;
static volatile uint64_t g_bps = 0;
static char g_label[64] = "";

/* ---- Discovered ATSC subchannels (PAT + PMT + TVCT) & offline PSIP EPG ---- */
#define MAX_SUBCHANNELS 16
#define MAX_ELEM_PIDS   16
#define MAX_SECS        24
#define MAX_EPG_PIDS    16
#define MAX_EPG_EVENTS  192
#define GPS_UNIX_EPOCH  315964800ULL

typedef struct {
    int program;
    int major;
    int minor;
    int source_id;
    char short_name[24];
    int pmt_pid;
    int pcr_pid;
    char video[12];
    char audio[12];
    int elem_pids[MAX_ELEM_PIDS];
    int elem_count;
} Subchannel;

typedef struct {
    int active;
    int source_id;
    uint16_t event_id;
    uint64_t start_utc;
    uint64_t end_utc;
    char title[96];
    char desc[192];
} EpgEvent;

typedef struct {
    int active;
    uint16_t pid;
    uint8_t buf[4096];
    int len;
    int expected;
} PsiAsm;

static pthread_mutex_t g_meta_lock = PTHREAD_MUTEX_INITIALIZER;
static Subchannel g_subs[MAX_SUBCHANNELS];
static int g_sub_count = 0;
static PsiAsm g_psi[MAX_SECS];
static uint16_t g_epg_pids[MAX_EPG_PIDS];
static int g_epg_pid_count = 0;
static EpgEvent g_events[MAX_EPG_EVENTS];
static int g_epg_count = 0;
static int g_epg_huff_skip = 0;
static int g_gps_utc_offset = 18;
static uint64_t g_stt_utc = 0;
static uint64_t g_stt_mono_ms = 0;

/* ---- Persistent RF channel scan results (/etc/dualhd/channels.tsv) ---- */
#define CHANNELS_PATH "/etc/dualhd/channels.tsv"
#define MAX_SCANNED   36

typedef struct {
    int program;
    int major;
    int minor;
    char short_name[24];
    char video[12];
    char audio[12];
} ScannedSub;

typedef struct {
    int rf;
    uint64_t freq_hz;
    int rssi_dbm;
    double snr_db;
    int sub_count;
    ScannedSub subs[MAX_SUBCHANNELS];
} ScannedChannel;

static pthread_mutex_t g_scan_lock = PTHREAD_MUTEX_INITIALIZER;
static ScannedChannel g_scanned[MAX_SCANNED];
static int g_scanned_count = 0;
static volatile int g_scan_running = 0;
static volatile int g_scan_cancel = 0;
static volatile int g_scan_rf = 0;
static volatile int g_scan_done = 0;
static volatile int g_scan_total = 0;
static volatile int g_scan_found = 0;
static int g_scan_start_rf = 2;
static int g_scan_end_rf = 36;

/* Ring buffer for fan-out to multiple HTTP /live.ts clients */
static pthread_mutex_t g_ring_lock = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t g_ring_cond = PTHREAD_COND_INITIALIZER;
static uint8_t g_ring[RING_SIZE];
static uint64_t g_ring_write = 0;
static int g_client_count = 0;

static volatile uint64_t g_ring_skips = 0;
static volatile uint32_t g_meta_ver = 1;
static uint8_t g_psi_mask[8192];

/* TS 188-byte alignment carry buffer */
static uint8_t g_align_buf[USB_READ_SIZE + 512];
static size_t g_align_len = 0;

static void sanitize_json_str(char *s) {
    for (char *p = s; *p; p++) {
        if (*p == '"' || *p == '\\' || (unsigned char)*p < 0x20 || (unsigned char)*p > 0x7E) {
            *p = ' ';
        }
    }
}

static void reset_meta_locked(void) {
    memset(g_subs, 0, sizeof(g_subs));
    g_sub_count = 0;
    memset(g_psi, 0, sizeof(g_psi));
    memset(g_epg_pids, 0, sizeof(g_epg_pids));
    g_epg_pid_count = 0;
    memset(g_events, 0, sizeof(g_events));
    g_epg_count = 0;
    g_epg_huff_skip = 0;
    g_stt_utc = 0;
    g_stt_mono_ms = 0;
    memset(g_psi_mask, 0, sizeof(g_psi_mask));
    g_psi_mask[0x0000] = 1;
    g_psi_mask[0x1FFB] = 1;
    g_psi_mask[0x0911] = 1;
    g_pid0911_pkts = 0;
    g_pid0911_last_ms = 0;
    g_warn_hb_count = 0;
    g_warn_hb_last_ms = 0;
    g_warn_cmac_count = 0;
    g_warn_recent[0] = 0;
    g_meta_ver++;
}

static Subchannel *find_or_add_sub_locked(int program) {
    if (program <= 0) return NULL;
    for (int i = 0; i < g_sub_count; i++) {
        if (g_subs[i].program == program) return &g_subs[i];
    }
    if (g_sub_count >= MAX_SUBCHANNELS) return NULL;
    Subchannel *s = &g_subs[g_sub_count++];
    memset(s, 0, sizeof(*s));
    s->program = program;
    return s;
}

static const char *stream_type_label(uint8_t st, int *is_video, int *is_audio) {
    *is_video = 0;
    *is_audio = 0;
    switch (st) {
        case 0x01: case 0x02: *is_video = 1; return "MPEG-2";
        case 0x1B: *is_video = 1; return "H.264";
        case 0x24: *is_video = 1; return "H.265";
        case 0x03: case 0x04: *is_audio = 1; return "MPEG";
        case 0x0F: case 0x11: *is_audio = 1; return "AAC";
        case 0x81: *is_audio = 1; return "AC-3";
        case 0x87: *is_audio = 1; return "E-AC-3";
        default: return NULL;
    }
}

static void parse_pat_locked(const uint8_t *sec, int len) {
    if (len < 12 || sec[0] != 0x00) return;
    int sec_len = ((sec[1] & 0x0F) << 8) | sec[2];
    int end = sec_len + 3 - 4;
    if (end > len) end = len;
    for (int i = 8; i + 3 < end; i += 4) {
        int prog = (sec[i] << 8) | sec[i + 1];
        int pid = ((sec[i + 2] & 0x1F) << 8) | sec[i + 3];
        if (prog == 0 || pid <= 0 || pid >= 0x1FFF) continue;
        Subchannel *s = find_or_add_sub_locked(prog);
        if (s) {
            s->pmt_pid = pid;
            g_psi_mask[pid] = 1;
            g_meta_ver++;
        }
    }
}

static void parse_pmt_locked(const uint8_t *sec, int len) {
    if (len < 16 || sec[0] != 0x02) return;
    int sec_len = ((sec[1] & 0x0F) << 8) | sec[2];
    int end = sec_len + 3 - 4;
    if (end > len) end = len;
    int prog = (sec[3] << 8) | sec[4];
    int pcr_pid = ((sec[8] & 0x1F) << 8) | sec[9];
    int prog_info_len = ((sec[10] & 0x0F) << 8) | sec[11];
    Subchannel *s = find_or_add_sub_locked(prog);
    if (!s) return;
    s->pcr_pid = pcr_pid;
    s->elem_count = 0;
    s->video[0] = 0;
    s->audio[0] = 0;

    int i = 12 + prog_info_len;
    while (i + 4 < end) {
        uint8_t st = sec[i];
        int epid = ((sec[i + 1] & 0x1F) << 8) | sec[i + 2];
        int es_len = ((sec[i + 3] & 0x0F) << 8) | sec[i + 4];
        if (epid > 0 && epid < 0x1FFF && s->elem_count < MAX_ELEM_PIDS) {
            int dup = 0;
            for (int k = 0; k < s->elem_count; k++) {
                if (s->elem_pids[k] == epid) { dup = 1; break; }
            }
            if (!dup) s->elem_pids[s->elem_count++] = epid;
        }
        int is_v = 0, is_a = 0;
        const char *lbl = stream_type_label(st, &is_v, &is_a);
        if (lbl) {
            if (is_v && !s->video[0]) snprintf(s->video, sizeof(s->video), "%s", lbl);
            if (is_a && !s->audio[0]) snprintf(s->audio, sizeof(s->audio), "%s", lbl);
        }
        i += 5 + es_len;
    }
    g_meta_ver++;
}

static void parse_tvct_locked(const uint8_t *sec, int len) {
    if (len < 14 || sec[0] != 0xC8) return;
    int sec_len = ((sec[1] & 0x0F) << 8) | sec[2];
    int end = sec_len + 3 - 4;
    if (end > len) end = len;
    int num_ch = sec[9];
    int i = 10;
    for (int c = 0; c < num_ch && i + 31 < end; c++) {
        char name[16];
        int np = 0;
        for (int k = 0; k < 7; k++) {
            uint16_t ch = (uint16_t)((sec[i + k * 2] << 8) | sec[i + k * 2 + 1]);
            if (ch == 0) break;
            if (ch >= 0x20 && ch <= 0x7E) name[np++] = (char)ch;
        }
        while (np > 0 && name[np - 1] == ' ') np--;
        name[np] = 0;

        uint32_t majmin = ((uint32_t)(sec[i + 14] & 0x0F) << 16) |
                          ((uint32_t)sec[i + 15] << 8) |
                          (uint32_t)sec[i + 16];
        int major = (int)((majmin >> 10) & 0x3FF);
        int minor = (int)(majmin & 0x3FF);
        int prog = (sec[i + 24] << 8) | sec[i + 25];
        int source_id = (sec[i + 28] << 8) | sec[i + 29];
        int desc_len = ((sec[i + 30] & 0x03) << 8) | sec[i + 31];
        if (prog > 0) {
            Subchannel *s = find_or_add_sub_locked(prog);
            if (s) {
                s->major = major;
                s->minor = minor;
                if (source_id > 0) s->source_id = source_id;
                if (name[0]) {
                    snprintf(s->short_name, sizeof(s->short_name), "%s", name);
                    sanitize_json_str(s->short_name);
                }
            }
        }
        i += 32 + desc_len;
    }
}

static uint64_t current_utc_sec_locked(uint64_t tnow) {
    if (g_stt_utc > 0) {
        return g_stt_utc + (tnow >= g_stt_mono_ms ? (tnow - g_stt_mono_ms) / 1000ULL : 0ULL);
    }
    time_t t = time(NULL);
    return (t > 1600000000) ? (uint64_t)t : 0ULL;
}

static int is_epg_pid_locked(uint16_t pid) {
    for (int i = 0; i < g_epg_pid_count; i++) {
        if (g_epg_pids[i] == pid) return 1;
    }
    return 0;
}

static void add_epg_pid_locked(uint16_t pid) {
    if (pid == 0 || pid == 0x1FFB || pid >= 0x1FFF) return;
    if (is_epg_pid_locked(pid) || g_epg_pid_count >= MAX_EPG_PIDS) return;
    g_epg_pids[g_epg_pid_count++] = pid;
    g_psi_mask[pid] = 1;
}

static void decode_mss(const uint8_t *mss, int mss_len, char *out, size_t out_sz, int *huff_skip) {
    if (!out || out_sz == 0) return;
    out[0] = 0;
    if (!mss || mss_len < 1) return;
    int num_str = mss[0];
    int p = 1;
    for (int s = 0; s < num_str && p + 4 <= mss_len; s++) {
        int is_eng = (mss[p] == 'e' && mss[p + 1] == 'n' && mss[p + 2] == 'g');
        int num_seg = mss[p + 3];
        p += 4;
        char tmp[256];
        size_t tp = 0;
        for (int g = 0; g < num_seg && p + 3 <= mss_len; g++) {
            uint8_t comp = mss[p];
            uint8_t mode = mss[p + 1];
            int nbytes = mss[p + 2];
            p += 3;
            if (p + nbytes > mss_len) { p = mss_len; break; }
            if (comp == 0x00) {
                if (mode == 0x3F) {
                    for (int k = 0; k + 1 < nbytes && tp + 1 < sizeof(tmp); k += 2) {
                        uint16_t ch = (uint16_t)((mss[p + k] << 8) | mss[p + k + 1]);
                        tmp[tp++] = (ch >= 0x20 && ch <= 0x7E) ? (char)ch : ' ';
                    }
                } else {
                    for (int k = 0; k < nbytes && tp + 1 < sizeof(tmp); k++) {
                        uint8_t ch = mss[p + k];
                        tmp[tp++] = (ch >= 0x20 && ch <= 0x7E) ? (char)ch : ' ';
                    }
                }
            } else if (huff_skip) {
                (*huff_skip)++;
            }
            p += nbytes;
        }
        while (tp > 0 && tmp[tp - 1] == ' ') tp--;
        tmp[tp] = 0;
        sanitize_json_str(tmp);
        if (tmp[0] && (is_eng || !out[0])) {
            snprintf(out, out_sz, "%s", tmp);
            if (is_eng) return;
        }
    }
}

static void parse_stt_locked(const uint8_t *sec, int len, uint64_t tnow) {
    if (len < 18 || sec[0] != 0xCD) return;
    uint32_t sys_gps = ((uint32_t)sec[9] << 24) | ((uint32_t)sec[10] << 16) |
                       ((uint32_t)sec[11] << 8) | (uint32_t)sec[12];
    int offset = sec[13];
    if (offset >= 0 && offset <= 60) g_gps_utc_offset = offset;
    if (sys_gps > 1000000000U) {
        g_stt_utc = (uint64_t)sys_gps + GPS_UNIX_EPOCH - (uint64_t)g_gps_utc_offset;
        g_stt_mono_ms = tnow;
    }
}

static void parse_mgt_locked(const uint8_t *sec, int len) {
    if (len < 15 || sec[0] != 0xC7) return;
    int sec_len = ((sec[1] & 0x0F) << 8) | sec[2];
    int end = sec_len + 3 - 4;
    if (end > len) end = len;
    int tables = (sec[9] << 8) | sec[10];
    int i = 11;
    for (int t = 0; t < tables && i + 10 < end; t++) {
        uint16_t ttype = (uint16_t)((sec[i] << 8) | sec[i + 1]);
        uint16_t tpid = (uint16_t)(((sec[i + 2] & 0x1F) << 8) | sec[i + 3]);
        int desc_len = ((sec[i + 9] & 0x0F) << 8) | sec[i + 10];
        if ((ttype >= 0x0100 && ttype <= 0x0107) || (ttype >= 0x0200 && ttype <= 0x0201)) {
            add_epg_pid_locked(tpid);
        }
        i += 11 + desc_len;
    }
}

static EpgEvent *find_or_add_event_locked(int source_id, uint16_t event_id, uint64_t utc_now) {
    if (source_id <= 0) return NULL;
    for (int i = 0; i < MAX_EPG_EVENTS; i++) {
        if (g_events[i].active && g_events[i].source_id == source_id && g_events[i].event_id == event_id) {
            return &g_events[i];
        }
    }
    int free_idx = -1, oldest_idx = 0;
    uint64_t oldest_end = UINT64_MAX;
    for (int i = 0; i < MAX_EPG_EVENTS; i++) {
        if (!g_events[i].active) { free_idx = i; break; }
        if (utc_now > 0 && g_events[i].end_utc < utc_now && g_events[i].end_utc < oldest_end) {
            oldest_end = g_events[i].end_utc;
            oldest_idx = i;
        }
    }
    int idx = (free_idx >= 0) ? free_idx : oldest_idx;
    if (!g_events[idx].active) g_epg_count++;
    memset(&g_events[idx], 0, sizeof(g_events[idx]));
    g_events[idx].active = 1;
    g_events[idx].source_id = source_id;
    g_events[idx].event_id = event_id;
    return &g_events[idx];
}

static void parse_eit_locked(const uint8_t *sec, int len, uint64_t tnow) {
    if (len < 14 || sec[0] != 0xCB) return;
    int sec_len = ((sec[1] & 0x0F) << 8) | sec[2];
    int end = sec_len + 3 - 4;
    if (end > len) end = len;
    int source_id = (sec[3] << 8) | sec[4];
    int num_ev = sec[9];
    uint64_t utc_now = current_utc_sec_locked(tnow);
    int i = 10;
    for (int e = 0; e < num_ev && i + 11 < end; e++) {
        uint16_t event_id = (uint16_t)(((sec[i] & 0x3F) << 8) | sec[i + 1]);
        uint32_t start_gps = ((uint32_t)sec[i + 2] << 24) | ((uint32_t)sec[i + 3] << 16) |
                             ((uint32_t)sec[i + 4] << 8) | (uint32_t)sec[i + 5];
        uint32_t dur_sec = ((uint32_t)(sec[i + 6] & 0x0F) << 16) |
                           ((uint32_t)sec[i + 7] << 8) | (uint32_t)sec[i + 8];
        int title_len = sec[i + 9];
        if (i + 10 + title_len + 2 > end) break;
        int desc_len = ((sec[i + 10 + title_len] & 0x0F) << 8) | sec[i + 11 + title_len];
        uint64_t start_utc = (uint64_t)start_gps + GPS_UNIX_EPOCH - (uint64_t)g_gps_utc_offset;
        uint64_t end_utc = start_utc + (uint64_t)dur_sec;
        if (dur_sec > 0 && (utc_now == 0 || end_utc >= utc_now)) {
            char title[96];
            decode_mss(sec + i + 10, title_len, title, sizeof(title), &g_epg_huff_skip);
            if (title[0]) {
                EpgEvent *ev = find_or_add_event_locked(source_id, event_id, utc_now);
                if (ev) {
                    ev->start_utc = start_utc;
                    ev->end_utc = end_utc;
                    snprintf(ev->title, sizeof(ev->title), "%s", title);
                }
            }
        }
        i += 12 + title_len + desc_len;
    }
}

static void parse_ett_locked(const uint8_t *sec, int len) {
    if (len < 17 || sec[0] != 0xCC) return;
    int sec_len = ((sec[1] & 0x0F) << 8) | sec[2];
    int end = sec_len + 3 - 4;
    if (end > len) end = len;
    uint32_t etm_id = ((uint32_t)sec[9] << 24) | ((uint32_t)sec[10] << 16) |
                      ((uint32_t)sec[11] << 8) | (uint32_t)sec[12];
    if ((etm_id & 0x03) != 0x02) return;
    int source_id = (int)((etm_id >> 16) & 0xFFFF);
    uint16_t event_id = (uint16_t)((etm_id >> 2) & 0x3FFF);
    char desc[192];
    decode_mss(sec + 13, end - 13, desc, sizeof(desc), &g_epg_huff_skip);
    if (!desc[0]) return;
    for (int i = 0; i < MAX_EPG_EVENTS; i++) {
        if (g_events[i].active && g_events[i].source_id == source_id && g_events[i].event_id == event_id) {
            snprintf(g_events[i].desc, sizeof(g_events[i].desc), "%s", desc);
            break;
        }
    }
}

static void find_now_next_locked(int source_id, uint64_t utc_now, const EpgEvent **out_now, const EpgEvent **out_next) {
    *out_now = NULL;
    *out_next = NULL;
    if (source_id <= 0 || utc_now == 0) return;
    uint64_t next_start = UINT64_MAX;
    for (int i = 0; i < MAX_EPG_EVENTS; i++) {
        const EpgEvent *ev = &g_events[i];
        if (!ev->active || ev->source_id != source_id) continue;
        if (ev->start_utc <= utc_now && utc_now < ev->end_utc) {
            *out_now = ev;
        } else if (ev->start_utc > utc_now && ev->start_utc < next_start) {
            next_start = ev->start_utc;
            *out_next = ev;
        }
    }
}

static PsiAsm *get_psi_slot_locked(uint16_t pid) {
    for (int i = 0; i < MAX_SECS; i++) {
        if (g_psi[i].active && g_psi[i].pid == pid) return &g_psi[i];
    }
    for (int i = 0; i < MAX_SECS; i++) {
        if (!g_psi[i].active) {
            g_psi[i].active = 1;
            g_psi[i].pid = pid;
            g_psi[i].len = 0;
            g_psi[i].expected = 0;
            return &g_psi[i];
        }
    }
    return NULL;
}

static int is_pmt_pid_locked(uint16_t pid) {
    for (int i = 0; i < g_sub_count; i++) {
        if (g_subs[i].pmt_pid == (int)pid) return 1;
    }
    return 0;
}

static void feed_psi_packet_locked(const uint8_t *pkt, uint16_t pid, uint64_t tnow) {
    int pusi = (pkt[1] & 0x40) != 0;
    int afc = (pkt[3] >> 4) & 0x03;
    if (afc == 0 || afc == 2) return;
    int off = 4;
    if (afc == 3) {
        int afl = pkt[4];
        off = 5 + afl;
    }
    if (off >= 188) return;

    PsiAsm *slot = get_psi_slot_locked(pid);
    if (!slot) return;

    if (pusi) {
        int ptr = pkt[off++];
        if (off + ptr >= 188) return;
        off += ptr;
        slot->len = 0;
        slot->expected = 0;
    } else if (slot->len == 0) {
        return;
    }

    int avail = 188 - off;
    if (slot->len + avail > (int)sizeof(slot->buf)) avail = (int)sizeof(slot->buf) - slot->len;
    if (avail <= 0) return;
    memcpy(slot->buf + slot->len, pkt + off, (size_t)avail);
    slot->len += avail;

    if (slot->expected == 0 && slot->len >= 3) {
        int sl = ((slot->buf[1] & 0x0F) << 8) | slot->buf[2];
        slot->expected = sl + 3;
        if (slot->expected > (int)sizeof(slot->buf) || slot->expected < 4) {
            slot->len = 0;
            slot->expected = 0;
            return;
        }
    }

    if (slot->expected > 0 && slot->len >= slot->expected) {
        uint8_t tid = slot->buf[0];
        if (pid == 0x0000) parse_pat_locked(slot->buf, slot->expected);
        else if (pid == 0x1FFB) {
            if (tid == 0xC8) parse_tvct_locked(slot->buf, slot->expected);
            else if (tid == 0xC7) parse_mgt_locked(slot->buf, slot->expected);
            else if (tid == 0xCD) parse_stt_locked(slot->buf, slot->expected, tnow);
        } else if (is_epg_pid_locked(pid)) {
            if (tid == 0xCB) parse_eit_locked(slot->buf, slot->expected, tnow);
            else if (tid == 0xCC) parse_ett_locked(slot->buf, slot->expected);
        } else {
            parse_pmt_locked(slot->buf, slot->expected);
        }
        slot->len = 0;
        slot->expected = 0;
    }
}

static void inspect_warn_packet_locked(const uint8_t *pkt, uint64_t tnow) {
    g_pid0911_pkts++;
    g_pid0911_last_ms = tnow;
    int afc = (pkt[3] >> 4) & 0x03;
    if (afc == 0 || afc == 2) return;
    int off = 4;
    if (afc == 3) off = 5 + pkt[4];
    if (off >= 188) return;
    int plen = 188 - off;
    const uint8_t *pay = pkt + off;

    /* Check for ASCII snippets inside PID 0x0911 payload (heartbeats / CMAC) */
    int run_start = -1, best_start = -1, best_len = 0;
    for (int i = 0; i <= plen; i++) {
        int ok = (i < plen && pay[i] >= 0x20 && pay[i] <= 0x7E);
        if (ok) {
            if (run_start < 0) run_start = i;
        } else if (run_start >= 0) {
            int rl = i - run_start;
            if (rl >= 6 && rl > best_len) { best_start = run_start; best_len = rl; }
            run_start = -1;
        }
    }
    if (best_len >= 6) {
        if (best_len > 150) best_len = 150;
        char snip[160];
        memcpy(snip, pay + best_start, (size_t)best_len);
        snip[best_len] = 0;
        sanitize_json_str(snip);
        if (strcasestr(snip, "CMAC") || strcasestr(snip, "WEA") || strcasestr(snip, "WARN")) {
            g_warn_cmac_count++;
        }
        snprintf(g_warn_recent, sizeof(g_warn_recent), "[0x0911] %s", snip);
    } else if ((pkt[1] & 0x40) != 0) {
        /* Count periodic PID 0x0911 PUSI frames as heartbeat activity */
        if (tnow - g_warn_hb_last_ms >= 5000 || g_warn_hb_count == 0) {
            g_warn_hb_count++;
            g_warn_hb_last_ms = tnow;
            if (!g_warn_recent[0]) {
                snprintf(g_warn_recent, sizeof(g_warn_recent), "[0x0911] Heartbeat Message");
            }
        }
    }
}

static int packet_matches_program_locked(const uint8_t *pkt, int target_prog) {
    if (target_prog <= 0) return 1;
    uint16_t pid = (uint16_t)(((pkt[1] & 0x1F) << 8) | pkt[2]);
    if (pid == 0x0000 || pid == 0x1FFB) return 1;
    for (int i = 0; i < g_sub_count; i++) {
        if (g_subs[i].program == target_prog) {
            if (g_subs[i].pmt_pid == (int)pid || g_subs[i].pcr_pid == (int)pid) return 1;
            for (int k = 0; k < g_subs[i].elem_count; k++) {
                if (g_subs[i].elem_pids[k] == (int)pid) return 1;
            }
            return 0;
        }
    }
    return 1; /* Pass through until PAT/PMT discovered */
}

static void on_signal(int sig) {
    (void)sig;
    g_running = 0;
    pthread_mutex_lock(&g_ring_lock);
    pthread_cond_broadcast(&g_ring_cond);
    pthread_mutex_unlock(&g_ring_lock);
}

static uint64_t now_ms(void) {
    struct timeval tv;
    gettimeofday(&tv, NULL);
    return (uint64_t)tv.tv_sec * 1000ULL + (uint64_t)(tv.tv_usec / 1000);
}

static void sleep_ms(int ms) {
    struct timespec ts;
    ts.tv_sec = ms / 1000;
    ts.tv_nsec = (long)(ms % 1000) * 1000000L;
    nanosleep(&ts, NULL);
}

static uint64_t atsc_rf_to_hz(int rf) {
    if (rf >= 2 && rf <= 4)   return (uint64_t)(57 + (rf - 2) * 6) * 1000000ULL;
    if (rf >= 5 && rf <= 6)   return (uint64_t)(79 + (rf - 5) * 6) * 1000000ULL;
    if (rf >= 7 && rf <= 13)  return (uint64_t)(177 + (rf - 7) * 6) * 1000000ULL;
    if (rf >= 14 && rf <= 36) return (uint64_t)(473 + (rf - 14) * 6) * 1000000ULL;
    return 0;
}

/* ---- Firmware loader ---- */
static int load_fw_file(void) {
    FILE *fp = fopen(g_fw_path, "rb");
    if (!fp) return 0;
    fseek(fp, 0, SEEK_END);
    long sz = ftell(fp);
    fseek(fp, 0, SEEK_SET);
    if (sz <= 0 || sz > MAX_FW_SIZE || (sz % 17) != 0) {
        fclose(fp);
        fprintf(stderr, "[fw] Invalid firmware size: %ld (expected %s, multiple of 17)\n", sz, g_fw_path);
        return 0;
    }
    uint8_t *buf = malloc((size_t)sz);
    if (!buf) {
        fclose(fp);
        return 0;
    }
    size_t got = fread(buf, 1, (size_t)sz, fp);
    fclose(fp);
    if (got != (size_t)sz) {
        free(buf);
        return 0;
    }
    free(g_fw_bytes);
    g_fw_bytes = buf;
    g_fw_size = (size_t)sz;
    g_fw_flashed = 0;
    fprintf(stderr, "[fw] Loaded %zu bytes from %s\n", g_fw_size, g_fw_path);
    return 1;
}

/* ---- EM28174 / I2C / LGDT3306A / Si2157 low-level helpers ---- */
static int em_read_reg(uint16_t reg) {
    uint8_t val = 0;
    int n = libusb_control_transfer(g_dev, 0xC0, 0x00, 0x0000, reg, &val, 1, 500);
    return (n >= 1) ? (int)val : -1;
}

static int em_write_reg(uint16_t reg, uint8_t val) {
    int n = libusb_control_transfer(g_dev, 0x40, 0x00, 0x0000, reg, &val, 1, 500);
    return (n >= 0) ? 0 : -1;
}

static int em_write_bits(uint16_t reg, uint8_t val, uint8_t mask) {
    int cur = em_read_reg(reg);
    if (cur < 0) return -1;
    uint8_t next = (uint8_t)((cur & ~mask) | (val & mask));
    return em_write_reg(reg, next);
}

static void select_i2c_bus1(void) {
    em_write_reg(0x06, 0x45);
}

static int i2c_write(uint8_t addr7, uint8_t *data, uint16_t len, int stop) {
    uint8_t req = stop ? 0x02 : 0x03;
    int n = libusb_control_transfer(g_dev, 0x40, req, 0x0000, (uint16_t)((addr7 & 0x7F) << 1), data, len, 600);
    int r05 = em_read_reg(0x05);
    return (n >= 0 && r05 == 0x00) ? 0 : -1;
}

static int i2c_read(uint8_t addr7, uint8_t *buf, uint16_t len, int stop) {
    uint8_t req = stop ? 0x02 : 0x03;
    int n = libusb_control_transfer(g_dev, 0xC0, req, 0x0000, (uint16_t)((addr7 & 0x7F) << 1), buf, len, 600);
    int r05 = em_read_reg(0x05);
    return (n >= 1 && r05 == 0x00) ? n : -1;
}

static int lg_read(uint8_t addr, uint16_t reg16) {
    uint8_t b[2] = { (uint8_t)((reg16 >> 8) & 0xFF), (uint8_t)(reg16 & 0xFF) };
    if (i2c_write(addr, b, 2, 0) < 0) return -1;
    uint8_t v = 0;
    if (i2c_read(addr, &v, 1, 1) < 1) return -1;
    return (int)v;
}

static int lg_write(uint8_t addr, uint16_t reg16, uint8_t val) {
    uint8_t b[3] = { (uint8_t)((reg16 >> 8) & 0xFF), (uint8_t)(reg16 & 0xFF), val };
    return i2c_write(addr, b, 3, 1);
}

static int lg_set_bit(uint8_t addr, uint16_t reg16, int bit, int onoff) {
    int cur = lg_read(addr, reg16);
    if (cur < 0) return -1;
    uint8_t mask = (uint8_t)(1U << bit);
    uint8_t next = onoff ? (uint8_t)(cur | mask) : (uint8_t)(cur & ~mask);
    return lg_write(addr, reg16, next);
}

static int set_i2c_gate(int enable) {
    select_i2c_bus1();
    int cur = lg_read(T0_DEMOD_ADDR, 0x0002);
    if (cur < 0) return -1;
    uint8_t next = enable ? (uint8_t)(cur & 0x7F) : (uint8_t)(cur | 0x80);
    return lg_write(T0_DEMOD_ADDR, 0x0002, next);
}

static int si_cmd(uint8_t *cmd, uint16_t cmd_len, uint8_t *resp, uint16_t resp_len, int timeout_ms) {
    if (i2c_write(T0_TUNER_ADDR, cmd, cmd_len, 1) < 0) return -1;
    uint64_t deadline = now_ms() + (uint64_t)timeout_ms;
    uint8_t tmp[16];
    uint8_t *dst = resp ? resp : tmp;
    uint16_t dlen = resp ? resp_len : 1;
    while (now_ms() < deadline) {
        int n = i2c_read(T0_TUNER_ADDR, dst, dlen, 1);
        if (n >= 1 && (dst[0] & 0x80)) {
            if (dst[0] & 0x40) return -2;
            return n;
        }
        sleep_ms(4);
    }
    return -3;
}

static void init_bridge(void) {
    em_write_reg(0x80, 0xBF); sleep_ms(100);
    em_write_reg(0x80, 0xFF); sleep_ms(100);
    em_write_reg(0x80, 0xDF); sleep_ms(100);
    em_write_reg(0x80, 0xFF); sleep_ms(100);
    em_write_reg(0x5F, 0x00); sleep_ms(50);
    select_i2c_bus1();
}

static void set_led(int on) {
    em_write_bits(0x80, on ? 0x00 : 0x02, 0x02);
}

static void set_ts_capture(int enable) {
    if (enable) em_write_reg(0x5D, 0x40);
    em_write_bits(0x5F, enable ? 0x01 : 0x00, 0x03);
}

static int flash_si2157_locked(void) {
    if (!g_fw_bytes || g_fw_size == 0 || (g_fw_size % 17) != 0) {
        fprintf(stderr, "[fw] Cannot flash: firmware not loaded\n");
        return -1;
    }
    if (set_i2c_gate(1) < 0) return -1;

    uint8_t power_up[15] = {
        0xC0, 0x00, 0x0C, 0x00, 0x00, 0x01, 0x01, 0x01,
        0x01, 0x01, 0x01, 0x02, 0x00, 0x00, 0x01
    };
    int rc = si_cmd(power_up, sizeof(power_up), NULL, 1, 500);
    if (rc < 0) {
        set_i2c_gate(0);
        fprintf(stderr, "[fw] POWER_UP failed rc=%d\n", rc);
        return -1;
    }

    size_t off = 0;
    while (off < g_fw_size) {
        uint8_t len = g_fw_bytes[off];
        if (len < 1 || len > 16) {
            set_i2c_gate(0);
            return -1;
        }
        rc = si_cmd(g_fw_bytes + off + 1, len, NULL, 1, 400);
        if (rc < 0) {
            set_i2c_gate(0);
            fprintf(stderr, "[fw] chunk @%zu failed rc=%d\n", off, rc);
            return -1;
        }
        off += 17;
    }

    uint8_t exit_boot[2] = { 0x01, 0x01 };
    if (si_cmd(exit_boot, 2, NULL, 1, 500) < 0) {
        set_i2c_gate(0);
        return -1;
    }
    uint8_t get_rev[1] = { 0x11 };
    uint8_t rev[10] = {0};
    if (si_cmd(get_rev, 1, rev, 10, 300) >= 5) {
        snprintf(g_fw_rev, sizeof(g_fw_rev), "%c.%c.%u", (char)rev[2], (char)rev[3], (unsigned)rev[4]);
    } else {
        snprintf(g_fw_rev, sizeof(g_fw_rev), "ok");
    }
    set_i2c_gate(0);
    g_fw_flashed = 1;
    fprintf(stderr, "[fw] Si2157 firmware active: %s\n", g_fw_rev);
    return 0;
}

static void configure_lgdt3306a(int spec_inv) {
    select_i2c_bus1();
    lg_set_bit(T0_DEMOD_ADDR, 0x0003, 6, 0);
    int cur04 = lg_read(T0_DEMOD_ADDR, 0x0004);
    if (cur04 >= 0) lg_write(T0_DEMOD_ADDR, 0x0004, (uint8_t)((cur04 | 0x80) & ~0x0C));
    lg_set_bit(T0_DEMOD_ADDR, 0x0005, 6, 0);
    int cur05 = lg_read(T0_DEMOD_ADDR, 0x0005);
    if (cur05 >= 0) lg_write(T0_DEMOD_ADDR, 0x0005, (uint8_t)((cur05 & 0xC0) | 0x25));
    lg_write(T0_DEMOD_ADDR, 0x0006, 0x64);

    /* Serial MPEG-TS, byte SOP, TPCLKSUPB | RISING | VALID_HIGH */
    lg_set_bit(T0_DEMOD_ADDR, 0x0071, 7, 0);
    lg_set_bit(T0_DEMOD_ADDR, 0x0071, 6, 0);
    int cur70 = lg_read(T0_DEMOD_ADDR, 0x0070);
    if (cur70 >= 0) lg_write(T0_DEMOD_ADDR, 0x0070, (uint8_t)(cur70 | 0x16));

    lg_write(T0_DEMOD_ADDR, 0x0008, 0x80);
    int cur02 = lg_read(T0_DEMOD_ADDR, 0x0002);
    if (cur02 >= 0) {
        cur02 &= ~0x0C;
        lg_write(T0_DEMOD_ADDR, 0x0002, spec_inv ? (uint8_t)(cur02 | 0x04) : (uint8_t)cur02);
    }
    int cur09 = lg_read(T0_DEMOD_ADDR, 0x0009);
    if (cur09 >= 0) lg_write(T0_DEMOD_ADDR, 0x0009, (uint8_t)((cur09 & 0xE3) | 0x0C));
    lg_write(T0_DEMOD_ADDR, 0x0010, 0x34);
    lg_write(T0_DEMOD_ADDR, 0x0011, 0x00);

    lg_set_bit(T0_DEMOD_ADDR, 0x0000, 7, 0);
    sleep_ms(20);
    lg_set_bit(T0_DEMOD_ADDR, 0x0000, 7, 1);
    sleep_ms(20);
}

static void read_demod_status_locked(int *out_locked, double *out_snr) {
    select_i2c_bus1();
    int r80 = lg_read(T0_DEMOD_ADDR, 0x0080);
    int rA6 = lg_read(T0_DEMOD_ADDR, 0x00A6);
    int ec = lg_read(T0_DEMOD_ADDR, 0x00EC);
    int ed = lg_read(T0_DEMOD_ADDR, 0x00ED);
    int e8 = lg_read(T0_DEMOD_ADDR, 0x00E8);
    int e9 = lg_read(T0_DEMOD_ADDR, 0x00E9);
    if (r80 < 0 || rA6 < 0) {
        *out_locked = 0;
        *out_snr = 0.0;
        return;
    }
    int sys = (r80 & 0x10) != 0;
    int sync = (rA6 & 0x80) != 0;
    *out_locked = (sync || sys) ? 1 : 0;
    double mse = (ec >= 0 && ed >= 0) ? (double)((ec << 8) | ed) : 0.0;
    double pwr = (e8 >= 0 && e9 >= 0) ? (double)((e8 << 8) | e9) : 0.0;
    *out_snr = (mse > 0.0 && pwr > 0.0) ? (10.0 * log10(pwr / mse)) : 0.0;
    if (*out_snr < 0.0) *out_snr = 0.0;
}

static int open_usb_locked(void) {
    if (g_dev) return 0;
    g_dev = libusb_open_device_with_vid_pid(g_usb_ctx, DUALHD_VID, DUALHD_PID_BULK);
    if (!g_dev) return -1;
    libusb_set_auto_detach_kernel_driver(g_dev, 1);
    if (libusb_claim_interface(g_dev, 0) < 0) {
        fprintf(stderr, "[usb] claim_interface(0) failed\n");
        libusb_close(g_dev);
        g_dev = NULL;
        return -1;
    }
    libusb_set_interface_alt_setting(g_dev, 0, 0);
    init_bridge();
    g_usb_connected = 1;
    g_fw_flashed = 0;
    fprintf(stderr, "[usb] Opened Hauppauge WinTV-dualHD 2040:826D\n");
    return 0;
}

static void close_usb_locked(void) {
    if (!g_dev) return;
    set_ts_capture(0);
    set_led(0);
    libusb_release_interface(g_dev, 0);
    libusb_close(g_dev);
    g_dev = NULL;
    g_usb_connected = 0;
    g_fw_flashed = 0;
    g_streaming = 0;
    g_ts_hw_on = 0;
    g_ts_burst_until = 0;
    g_locked = 0;
    g_bps = 0;
}

static int tune_rf_locked(int rf, const char *label, int start_stream) {
    uint64_t hz = atsc_rf_to_hz(rf);
    if (hz == 0) return -1;
    if (open_usb_locked() < 0) return -2;
    if (!g_fw_flashed && flash_si2157_locked() < 0) return -3;

    set_ts_capture(0);
    if (set_i2c_gate(1) < 0) return -4;

    uint8_t dtv_mode[6] = { 0x14, 0x00, 0x03, 0x07, 0x06, 0x01 };
    uint8_t lif_freq[6] = { 0x14, 0x00, 0x06, 0x07, 0xB2, 0x0C };
    uint8_t tune_cmd[8] = {
        0x41, 0x00, 0x00, 0x00,
        (uint8_t)(hz & 0xFF),
        (uint8_t)((hz >> 8) & 0xFF),
        (uint8_t)((hz >> 16) & 0xFF),
        (uint8_t)((hz >> 24) & 0xFF)
    };
    si_cmd(dtv_mode, 6, NULL, 4, 300);
    si_cmd(lif_freq, 6, NULL, 4, 300);
    si_cmd(tune_cmd, 8, NULL, 1, 500);
    sleep_ms(30);

    uint8_t st_cmd[2] = { 0x42, 0x00 };
    uint8_t st_resp[12] = {0};
    int rssi = -120;
    if (si_cmd(st_cmd, 2, st_resp, 12, 300) >= 4) {
        int raw = st_resp[3];
        rssi = (raw > 127) ? (raw - 256) : raw;
    }
    set_i2c_gate(0);

    int locked = 0;
    double snr = 0.0;
    configure_lgdt3306a(1);
    for (int i = 0; i < 6; i++) {
        read_demod_status_locked(&locked, &snr);
        if (locked) break;
        sleep_ms(200);
    }
    if (!locked) {
        configure_lgdt3306a(0);
        for (int i = 0; i < 6; i++) {
            read_demod_status_locked(&locked, &snr);
            if (locked) break;
            sleep_ms(200);
        }
    }

    g_rf = rf;
    g_freq_hz = hz;
    g_rssi_dbm = rssi;
    g_snr_db = snr;
    g_locked = locked;
    g_align_len = 0;
    pthread_mutex_lock(&g_meta_lock);
    reset_meta_locked();
    pthread_mutex_unlock(&g_meta_lock);
    if (label && label[0]) {
        snprintf(g_label, sizeof(g_label), "%s", label);
        sanitize_json_str(g_label);
    } else {
        snprintf(g_label, sizeof(g_label), "RF %d", rf);
    }

    set_led(locked);
    g_ts_hw_on = 0;
    if (start_stream && locked) {
        g_streaming = 1;
        uint64_t now = now_ms();
        g_ts_burst_until = now + 3500ULL; /* brief burst to discover .1/.2/.3 subchannels + STT/MGT */
        g_meta_until = now + 8000ULL;     /* skip heavy PAT/PMT parsing after subchannels load */
        g_epg_until = now + 35000ULL;     /* gather offline ATSC PSIP EPG (EIT/ETT) lightly */
    } else if (start_stream) {
        g_streaming = 0;
        g_ts_burst_until = 0;
        g_meta_until = 0;
        g_epg_until = 0;
        g_bps = 0;
    } else {
        set_ts_capture(0);
        g_streaming = 0;
        g_ts_burst_until = 0;
        g_meta_until = 0;
        g_epg_until = 0;
        g_bps = 0;
    }
    fprintf(stderr, "[tune] RF %d (%llu MHz) '%s': rssi=%ddBm lock=%d snr=%.1f dB stream=%d\n",
            rf, (unsigned long long)(hz / 1000000ULL), g_label, rssi, locked, snr, start_stream);
    return 0;
}

/* ---- Push aligned 188-byte packets into ring buffer & count PID 0x0911 ---- */
static void push_ts_bytes(const uint8_t *data, size_t len) {
    if (len == 0) return;
    if (g_align_len + len > sizeof(g_align_buf)) {
        g_align_len = 0;
    }
    memcpy(g_align_buf + g_align_len, data, len);
    size_t total = g_align_len + len;

    uint64_t tnow = now_ms();
    int parse_psi = (g_sub_count == 0 || tnow < g_meta_until);
    int parse_epg = (tnow < g_epg_until);
    size_t pos = 0;
    size_t tail = 0;

    while (pos + 188 <= total) {
        size_t start = pos;
        while (start + 188 <= total) {
            if (g_align_buf[start] == 0x47 &&
                (start + 188 == total || g_align_buf[start + 188] == 0x47)) {
                break;
            }
            start++;
        }
        if (start + 188 > total) {
            tail = start;
            break;
        }
        size_t end = start;
        int want_tbl = (parse_psi || parse_epg);
        while (end + 188 <= total) {
            if (g_align_buf[end] != 0x47) break;
            const uint8_t *pkt = g_align_buf + end;
            uint16_t pid = (uint16_t)(((pkt[1] & 0x1F) << 8) | pkt[2]);
            if (pid == 0x0911 || (want_tbl && g_psi_mask[pid])) {
                if (pthread_mutex_trylock(&g_meta_lock) == 0) {
                    if (pid == 0x0911) {
                        inspect_warn_packet_locked(pkt, tnow);
                    } else if (parse_psi && (pid == 0x0000 || pid == 0x1FFB || is_pmt_pid_locked(pid))) {
                        feed_psi_packet_locked(pkt, pid, tnow);
                    } else if (parse_epg && (pid == 0x1FFB || is_epg_pid_locked(pid))) {
                        feed_psi_packet_locked(pkt, pid, tnow);
                    }
                    pthread_mutex_unlock(&g_meta_lock);
                }
            }
            end += 188;
        }

        size_t aligned_len = end - start;
        if (aligned_len > 0) {
            pthread_mutex_lock(&g_ring_lock);
            const uint8_t *src = g_align_buf + start;
            size_t wpos = 0;
            while (wpos < aligned_len) {
                size_t ring_off = (size_t)(g_ring_write % RING_SIZE);
                size_t chunk = RING_SIZE - ring_off;
                if (chunk > aligned_len - wpos) chunk = aligned_len - wpos;
                memcpy(g_ring + ring_off, src + wpos, chunk);
                g_ring_write += chunk;
                wpos += chunk;
            }
            g_bytes_total += aligned_len;
            if (g_client_count > 0) pthread_cond_broadcast(&g_ring_cond);
            pthread_mutex_unlock(&g_ring_lock);
        }
        pos = end;
        tail = end;
    }

    size_t rem = total - tail;
    if (rem > 0 && rem <= 512) {
        memmove(g_align_buf, g_align_buf + tail, rem);
        g_align_len = rem;
    } else {
        g_align_len = 0;
    }
}

/* ---- Asynchronous multi-URB queue (keeps dwc2 pipe completely full) ---- */
static volatile int g_urbs_active = 0;
static volatile int g_urb_no_dev = 0;
static volatile uint64_t g_urb_errors = 0;
static volatile uint64_t g_urb_overflows = 0;
static int g_urb_inflight = 0;
static struct libusb_transfer *g_urbs[NUM_URBS];
static uint8_t g_urb_bufs[NUM_URBS][USB_READ_SIZE];

static void LIBUSB_CALL on_urb_complete(struct libusb_transfer *t) {
    if (t->status == LIBUSB_TRANSFER_COMPLETED && t->actual_length > 0) {
        push_ts_bytes(t->buffer, (size_t)t->actual_length);
    } else if (t->status == LIBUSB_TRANSFER_OVERFLOW) {
        g_urb_overflows++;
        if (t->actual_length > 0) push_ts_bytes(t->buffer, (size_t)t->actual_length);
    } else if (t->status == LIBUSB_TRANSFER_NO_DEVICE) {
        g_urb_no_dev = 1;
    } else if (t->status != LIBUSB_TRANSFER_CANCELLED && t->status != LIBUSB_TRANSFER_TIMED_OUT) {
        g_urb_errors++;
    }
    if (g_urbs_active && g_running && !g_urb_no_dev && t->status != LIBUSB_TRANSFER_CANCELLED) {
        if (libusb_submit_transfer(t) == 0) return;
    }
    if (g_urb_inflight > 0) g_urb_inflight--;
}

static void start_urbs(libusb_device_handle *h) {
    g_urb_no_dev = 0;
    g_urbs_active = 1;
    g_urb_inflight = 0;
    for (int i = 0; i < NUM_URBS; i++) {
        g_urbs[i] = libusb_alloc_transfer(0);
        if (!g_urbs[i]) continue;
        libusb_fill_bulk_transfer(g_urbs[i], h, T0_EP_IN, g_urb_bufs[i], USB_READ_SIZE, on_urb_complete, NULL, 1000);
        if (libusb_submit_transfer(g_urbs[i]) == 0) {
            g_urb_inflight++;
        } else {
            libusb_free_transfer(g_urbs[i]);
            g_urbs[i] = NULL;
        }
    }
}

static void stop_urbs(void) {
    g_urbs_active = 0;
    for (int i = 0; i < NUM_URBS; i++) {
        if (g_urbs[i]) libusb_cancel_transfer(g_urbs[i]);
    }
    int tries = 0;
    while (g_urb_inflight > 0 && tries < 25) {
        struct timeval tv = { .tv_sec = 0, .tv_usec = 30000 };
        libusb_handle_events_timeout(g_usb_ctx, &tv);
        tries++;
    }
    for (int i = 0; i < NUM_URBS; i++) {
        if (g_urbs[i]) {
            libusb_free_transfer(g_urbs[i]);
            g_urbs[i] = NULL;
        }
    }
    g_urb_inflight = 0;
}

static void *usb_reader_thread(void *arg) {
    (void)arg;
    uint64_t last_stat_ms = now_ms();
    uint64_t last_bytes = 0;

    while (g_running) {
        uint64_t tnow = now_ms();
        int viewers = 0;
        pthread_mutex_lock(&g_ring_lock);
        viewers = g_client_count;
        pthread_mutex_unlock(&g_ring_lock);

        int want_ts = (g_streaming && (viewers > 0 || tnow < g_ts_burst_until));
        if (!want_ts) {
            if (g_ts_hw_on) {
                stop_urbs();
                if (pthread_mutex_trylock(&g_usb_lock) == 0) {
                    if (g_dev) set_ts_capture(0);
                    g_ts_hw_on = 0;
                    g_bps = 0;
                    last_bytes = g_bytes_total;
                    pthread_mutex_unlock(&g_usb_lock);
                }
            }
            sleep_ms(100);
            continue;
        }

        if (!g_ts_hw_on) {
            pthread_mutex_lock(&g_usb_lock);
            libusb_device_handle *h = g_dev;
            if (h) {
                set_ts_capture(1);
                start_urbs(h);
                g_ts_hw_on = 1;
                last_bytes = g_bytes_total;
                last_stat_ms = tnow;
            }
            pthread_mutex_unlock(&g_usb_lock);
            if (!g_ts_hw_on) {
                sleep_ms(100);
                continue;
            }
        }

        struct timeval tv = { .tv_sec = 0, .tv_usec = 50000 };
        libusb_handle_events_timeout(g_usb_ctx, &tv);

        if (g_urb_no_dev) {
            fprintf(stderr, "[usb] Device disconnected\n");
            stop_urbs();
            pthread_mutex_lock(&g_usb_lock);
            close_usb_locked();
            pthread_mutex_unlock(&g_usb_lock);
            continue;
        }

        uint64_t t = now_ms();
        if (t - last_stat_ms >= 2000) {
            uint64_t b = g_bytes_total;
            g_bps = ((b - last_bytes) * 8ULL * 1000ULL) / (t - last_stat_ms);
            last_bytes = b;
            last_stat_ms = t;
        }
    }
    if (g_ts_hw_on) {
        stop_urbs();
        g_ts_hw_on = 0;
    }
    return NULL;
}

/* ---- Simple URL query helper ---- */
static int get_query_param(const char *query, const char *key, char *out, size_t out_sz) {
    if (!query || !key) return 0;
    size_t klen = strlen(key);
    const char *p = query;
    while (*p) {
        if (strncmp(p, key, klen) == 0 && p[klen] == '=') {
            const char *v = p + klen + 1;
            size_t i = 0;
            while (*v && *v != '&' && i + 1 < out_sz) {
                if (*v == '%' && isxdigit((unsigned char)v[1]) && isxdigit((unsigned char)v[2])) {
                    char hx[3] = { v[1], v[2], 0 };
                    out[i++] = (char)strtol(hx, NULL, 16);
                    v += 3;
                } else if (*v == '+') {
                    out[i++] = ' ';
                    v++;
                } else {
                    out[i++] = *v++;
                }
            }
            out[i] = 0;
            return 1;
        }
        p = strchr(p, '&');
        if (!p) break;
        p++;
    }
    return 0;
}

static int send_all(int fd, const void *buf, size_t len) {
    const uint8_t *p = (const uint8_t *)buf;
    size_t sent = 0;
    while (sent < len) {
        ssize_t n = send(fd, p + sent, len - sent, 0);
        if (n <= 0) {
            if (n < 0 && errno == EINTR) continue;
            return -1;
        }
        sent += (size_t)n;
    }
    return 0;
}

static void send_http(int fd, const char *status, const char *ctype, const char *body, size_t body_len) {
    char hdr[512];
    int hlen = snprintf(hdr, sizeof(hdr),
        "HTTP/1.1 %s\r\n"
        "Content-Type: %s\r\n"
        "Content-Length: %zu\r\n"
        "Access-Control-Allow-Origin: *\r\n"
        "Cache-Control: no-cache\r\n"
        "Connection: close\r\n\r\n",
        status, ctype, body_len);
    if (send_all(fd, hdr, (size_t)hlen) == 0 && body && body_len > 0) {
        send_all(fd, body, body_len);
    }
}

static void sanitize_tsv_field(char *s) {
    for (char *p = s; *p; p++) {
        if (*p == '\t' || *p == '\r' || *p == '\n') *p = ' ';
    }
    sanitize_json_str(s);
}

static void save_scanned_channels_locked(void) {
    mkdir("/etc/dualhd", 0755);
    FILE *fp = fopen(CHANNELS_PATH, "w");
    if (!fp) return;
    for (int i = 0; i < g_scanned_count; i++) {
        ScannedChannel *ch = &g_scanned[i];
        int snr10 = (int)(ch->snr_db * 10.0 + 0.5);
        fprintf(fp, "C\t%d\t%llu\t%d\t%d\t%d\n",
            ch->rf, (unsigned long long)ch->freq_hz, ch->rssi_dbm, snr10, ch->sub_count);
        for (int k = 0; k < ch->sub_count; k++) {
            ScannedSub *s = &ch->subs[k];
            char nm[24], vd[12], au[12];
            snprintf(nm, sizeof(nm), "%s", s->short_name);
            snprintf(vd, sizeof(vd), "%s", s->video);
            snprintf(au, sizeof(au), "%s", s->audio);
            sanitize_tsv_field(nm);
            sanitize_tsv_field(vd);
            sanitize_tsv_field(au);
            fprintf(fp, "S\t%d\t%d\t%d\t%d\t%s\t%s\t%s\n",
                ch->rf, s->program, s->major, s->minor,
                nm[0] ? nm : "-", vd[0] ? vd : "-", au[0] ? au : "-");
        }
    }
    fclose(fp);
}

static void load_scanned_channels(void) {
    FILE *fp = fopen(CHANNELS_PATH, "r");
    if (!fp) return;
    pthread_mutex_lock(&g_scan_lock);
    memset(g_scanned, 0, sizeof(g_scanned));
    g_scanned_count = 0;
    char line[256];
    while (fgets(line, sizeof(line), fp)) {
        char *nl = strpbrk(line, "\r\n");
        if (nl) *nl = 0;
        if (line[0] == 'C' && line[1] == '\t') {
            if (g_scanned_count >= MAX_SCANNED) continue;
            int rf = 0, rssi = -120, snr10 = 0, sc = 0;
            unsigned long long hz = 0;
            if (sscanf(line + 2, "%d\t%llu\t%d\t%d\t%d", &rf, &hz, &rssi, &snr10, &sc) >= 4 && rf >= 2 && rf <= 36) {
                ScannedChannel *ch = &g_scanned[g_scanned_count++];
                memset(ch, 0, sizeof(*ch));
                ch->rf = rf;
                ch->freq_hz = (uint64_t)hz;
                ch->rssi_dbm = rssi;
                ch->snr_db = (double)snr10 / 10.0;
            }
        } else if (line[0] == 'S' && line[1] == '\t') {
            char *cols[8] = {0};
            int nc = 0;
            char *p = line;
            while (p && nc < 8) {
                cols[nc++] = p;
                char *tab = strchr(p, '\t');
                if (tab) { *tab = 0; p = tab + 1; } else break;
            }
            if (nc >= 8) {
                int rf = atoi(cols[1]);
                for (int i = 0; i < g_scanned_count; i++) {
                    if (g_scanned[i].rf == rf && g_scanned[i].sub_count < MAX_SUBCHANNELS) {
                        ScannedSub *s = &g_scanned[i].subs[g_scanned[i].sub_count++];
                        s->program = atoi(cols[2]);
                        s->major = atoi(cols[3]);
                        s->minor = atoi(cols[4]);
                        if (strcmp(cols[5], "-") != 0) snprintf(s->short_name, sizeof(s->short_name), "%s", cols[5]);
                        if (strcmp(cols[6], "-") != 0) snprintf(s->video, sizeof(s->video), "%s", cols[6]);
                        if (strcmp(cols[7], "-") != 0) snprintf(s->audio, sizeof(s->audio), "%s", cols[7]);
                        sanitize_json_str(s->short_name);
                        break;
                    }
                }
            }
        }
    }
    pthread_mutex_unlock(&g_scan_lock);
    fclose(fp);
    fprintf(stderr, "[scan] Loaded %d saved RF channels from %s\n", g_scanned_count, CHANNELS_PATH);
}

static void upsert_scanned_channel_locked(const ScannedChannel *rec) {
    for (int i = 0; i < g_scanned_count; i++) {
        if (g_scanned[i].rf == rec->rf) {
            g_scanned[i] = *rec;
            return;
        }
    }
    if (g_scanned_count < MAX_SCANNED) {
        g_scanned[g_scanned_count++] = *rec;
    }
}

static int build_channels_json(char *buf, size_t sz) {
    pthread_mutex_lock(&g_scan_lock);
    size_t off = (size_t)snprintf(buf, sz,
        "{\"scanning\":%s,\"scan_rf\":%d,\"scan_done\":%d,\"scan_total\":%d,"
        "\"scan_found\":%d,\"count\":%d,\"channels\":[",
        g_scan_running ? "true" : "false",
        g_scan_rf, g_scan_done, g_scan_total, g_scan_found, g_scanned_count);
    for (int i = 0; i < g_scanned_count && off + 256 < sz; i++) {
        ScannedChannel *ch = &g_scanned[i];
        off += (size_t)snprintf(buf + off, sz - off,
            "%s{\"rf\":%d,\"freq_hz\":%llu,\"rssi_dbm\":%d,\"snr_db\":%.1f,\"subchannels\":[",
            i > 0 ? "," : "", ch->rf, (unsigned long long)ch->freq_hz, ch->rssi_dbm, ch->snr_db);
        for (int k = 0; k < ch->sub_count && off + 160 < sz; k++) {
            ScannedSub *s = &ch->subs[k];
            off += (size_t)snprintf(buf + off, sz - off,
                "%s{\"program\":%d,\"major\":%d,\"minor\":%d,\"name\":\"%s\",\"video\":\"%s\",\"audio\":\"%s\"}",
                k > 0 ? "," : "", s->program, s->major, s->minor, s->short_name, s->video, s->audio);
        }
        off += (size_t)snprintf(buf + off, sz - off, "]}");
    }
    pthread_mutex_unlock(&g_scan_lock);
    if (off + 4 < sz) off += (size_t)snprintf(buf + off, sz - off, "]}\n");
    return (int)off;
}

static void *scan_thread(void *arg) {
    (void)arg;
    int start_rf = g_scan_start_rf;
    int end_rf = g_scan_end_rf;
    if (start_rf < 2) start_rf = 2;
    if (end_rf > 36) end_rf = 36;
    if (end_rf < start_rf) end_rf = start_rf;

    /* Pause any active streaming cleanly so URBs don't race the tuner */
    g_streaming = 0;
    g_ts_burst_until = 0;
    for (int w = 0; w < 20 && g_ts_hw_on && g_running; w++) sleep_ms(100);

    pthread_mutex_lock(&g_scan_lock);
    if (start_rf == 2 && end_rf == 36) {
        memset(g_scanned, 0, sizeof(g_scanned));
        g_scanned_count = 0;
    }
    pthread_mutex_unlock(&g_scan_lock);

    g_scan_done = 0;
    g_scan_found = 0;
    g_scan_total = (end_rf - start_rf + 1);
    fprintf(stderr, "[scan] Starting RF scan %d..%d\n", start_rf, end_rf);

    for (int rf = start_rf; rf <= end_rf && g_running && !g_scan_cancel; rf++) {
        g_scan_rf = rf;
        pthread_mutex_lock(&g_usb_lock);
        int rc = tune_rf_locked(rf, "", 0);
        pthread_mutex_unlock(&g_usb_lock);

        if (rc == 0 && g_locked && !g_scan_cancel && g_running) {
            /* Brief safe 4 KB single-page capture burst to gather PAT/PMT/TVCT subchannels */
            uint64_t tnow = now_ms();
            g_ts_burst_until = tnow + 2600ULL;
            g_meta_until = tnow + 2600ULL;
            g_streaming = 1;
            for (int w = 0; w < 18 && g_running && !g_scan_cancel; w++) sleep_ms(150);
            g_streaming = 0;
            g_ts_burst_until = 0;
            for (int w = 0; w < 15 && g_ts_hw_on && g_running; w++) sleep_ms(100);

            ScannedChannel rec;
            memset(&rec, 0, sizeof(rec));
            rec.rf = rf;
            rec.freq_hz = g_freq_hz;
            rec.rssi_dbm = g_rssi_dbm;
            rec.snr_db = g_snr_db;
            pthread_mutex_lock(&g_meta_lock);
            rec.sub_count = g_sub_count;
            if (rec.sub_count > MAX_SUBCHANNELS) rec.sub_count = MAX_SUBCHANNELS;
            for (int i = 0; i < rec.sub_count; i++) {
                rec.subs[i].program = g_subs[i].program;
                rec.subs[i].major = g_subs[i].major;
                rec.subs[i].minor = g_subs[i].minor;
                snprintf(rec.subs[i].short_name, sizeof(rec.subs[i].short_name), "%s", g_subs[i].short_name);
                snprintf(rec.subs[i].video, sizeof(rec.subs[i].video), "%s", g_subs[i].video);
                snprintf(rec.subs[i].audio, sizeof(rec.subs[i].audio), "%s", g_subs[i].audio);
            }
            pthread_mutex_unlock(&g_meta_lock);

            pthread_mutex_lock(&g_scan_lock);
            upsert_scanned_channel_locked(&rec);
            g_scan_found = g_scanned_count;
            save_scanned_channels_locked();
            pthread_mutex_unlock(&g_scan_lock);
            fprintf(stderr, "[scan] FOUND RF %d: snr=%.1f dB rssi=%d dBm subs=%d\n",
                rf, rec.snr_db, rec.rssi_dbm, rec.sub_count);
        } else if (rc == -2 || rc == -3) {
            fprintf(stderr, "[scan] Aborting scan (rc=%d)\n", rc);
            break;
        }
        g_scan_done++;
    }

    pthread_mutex_lock(&g_usb_lock);
    if (g_dev) { set_ts_capture(0); set_led(0); }
    g_streaming = 0;
    g_bps = 0;
    pthread_mutex_unlock(&g_usb_lock);

    pthread_mutex_lock(&g_scan_lock);
    save_scanned_channels_locked();
    pthread_mutex_unlock(&g_scan_lock);

    fprintf(stderr, "[scan] Done: %d/%d scanned, %d channels saved\n",
        g_scan_done, g_scan_total, g_scanned_count);
    g_scan_rf = 0;
    g_scan_running = 0;
    g_scan_cancel = 0;
    return NULL;
}

static void build_status_json(char *buf, size_t sz) {
    pthread_mutex_lock(&g_usb_lock);
    int usb_ok = g_usb_connected || (g_dev != NULL);
    pthread_mutex_unlock(&g_usb_lock);

    Subchannel subs_snap[MAX_SUBCHANNELS];
    EpgEvent now_snap[MAX_SUBCHANNELS];
    EpgEvent next_snap[MAX_SUBCHANNELS];
    uint8_t has_now[MAX_SUBCHANNELS];
    uint8_t has_next[MAX_SUBCHANNELS];
    memset(has_now, 0, sizeof(has_now));
    memset(has_next, 0, sizeof(has_next));

    uint64_t tnow = now_ms();
    uint64_t utc_now = 0;
    int sub_n = 0, epg_n = 0, huff_n = 0;
    uint64_t p911 = 0, wlast = 0, whbc = 0, whbl = 0, wcmac = 0;
    char wrecent[192] = "";

    /* Snapshot briefly under g_meta_lock, format JSON completely lock-free */
    pthread_mutex_lock(&g_meta_lock);
    utc_now = current_utc_sec_locked(tnow);
    sub_n = g_sub_count;
    if (sub_n > MAX_SUBCHANNELS) sub_n = MAX_SUBCHANNELS;
    epg_n = g_epg_count;
    huff_n = g_epg_huff_skip;
    p911 = g_pid0911_pkts;
    wlast = g_pid0911_last_ms;
    whbc = g_warn_hb_count;
    whbl = g_warn_hb_last_ms;
    wcmac = g_warn_cmac_count;
    memcpy(wrecent, g_warn_recent, sizeof(wrecent));
    for (int i = 0; i < sub_n; i++) {
        subs_snap[i] = g_subs[i];
        const EpgEvent *ev_now = NULL, *ev_next = NULL;
        find_now_next_locked(subs_snap[i].source_id, utc_now, &ev_now, &ev_next);
        if (ev_now) { now_snap[i] = *ev_now; has_now[i] = 1; }
        if (ev_next) { next_snap[i] = *ev_next; has_next[i] = 1; }
    }
    pthread_mutex_unlock(&g_meta_lock);

    size_t off = (size_t)snprintf(buf, sz,
        "{\"usb_connected\":%s,\"fw_loaded\":%s,\"fw_size\":%zu,\"fw_version\":\"%s\","
        "\"streaming\":%s,\"capturing\":%s,\"locked\":%s,\"rf\":%d,\"freq_hz\":%llu,"
        "\"rssi_dbm\":%d,\"snr_db\":%.1f,\"bps\":%llu,\"clients\":%d,\"label\":\"%s\","
        "\"urb_err\":%llu,\"urb_ovf\":%llu,\"ring_skips\":%llu,\"utc_now\":%llu,\"epg_events\":%d,\"epg_huff_skip\":%d,"
        "\"scan_running\":%s,\"scan_rf\":%d,\"scan_done\":%d,\"scan_total\":%d,\"saved_channels\":%d,"
        "\"pid0911_pkts\":%llu,\"warn_last_seen_ms\":%llu,"
        "\"warn_hb_count\":%llu,\"warn_hb_last_ms\":%llu,"
        "\"warn_cmac_count\":%llu,\"warn_recent\":\"%s\",\"subchannels\":[",
        usb_ok ? "true" : "false",
        (g_fw_bytes != NULL) ? "true" : "false",
        g_fw_size,
        g_fw_rev,
        g_streaming ? "true" : "false",
        g_ts_hw_on ? "true" : "false",
        g_locked ? "true" : "false",
        g_rf,
        (unsigned long long)g_freq_hz,
        g_rssi_dbm,
        g_snr_db,
        (unsigned long long)g_bps,
        g_client_count,
        g_label,
        (unsigned long long)g_urb_errors,
        (unsigned long long)g_urb_overflows,
        (unsigned long long)g_ring_skips,
        (unsigned long long)utc_now,
        epg_n,
        huff_n,
        g_scan_running ? "true" : "false",
        g_scan_rf,
        g_scan_done,
        g_scan_total,
        g_scanned_count,
        (unsigned long long)p911,
        (unsigned long long)wlast,
        (unsigned long long)whbc,
        (unsigned long long)whbl,
        (unsigned long long)wcmac,
        wrecent);
    for (int i = 0; i < sub_n && off + 512 < sz; i++) {
        Subchannel *s = &subs_snap[i];
        off += (size_t)snprintf(buf + off, sz - off,
            "%s{\"program\":%d,\"major\":%d,\"minor\":%d,\"source_id\":%d,\"name\":\"%s\","
            "\"pmt_pid\":%d,\"pcr_pid\":%d,\"video\":\"%s\",\"audio\":\"%s\",\"pids\":[",
            i > 0 ? "," : "",
            s->program, s->major, s->minor, s->source_id, s->short_name,
            s->pmt_pid, s->pcr_pid, s->video, s->audio);
        for (int k = 0; k < s->elem_count && off + 16 < sz; k++) {
            off += (size_t)snprintf(buf + off, sz - off, "%s%d", k > 0 ? "," : "", s->elem_pids[k]);
        }
        off += (size_t)snprintf(buf + off, sz - off, "]");
        if (has_now[i] && off + 360 < sz) {
            off += (size_t)snprintf(buf + off, sz - off,
                ",\"now\":{\"title\":\"%s\",\"desc\":\"%s\",\"start\":%llu,\"end\":%llu}",
                now_snap[i].title, now_snap[i].desc,
                (unsigned long long)now_snap[i].start_utc, (unsigned long long)now_snap[i].end_utc);
        }
        if (has_next[i] && off + 360 < sz) {
            off += (size_t)snprintf(buf + off, sz - off,
                ",\"next\":{\"title\":\"%s\",\"desc\":\"%s\",\"start\":%llu,\"end\":%llu}",
                next_snap[i].title, next_snap[i].desc,
                (unsigned long long)next_snap[i].start_utc, (unsigned long long)next_snap[i].end_utc);
        }
        off += (size_t)snprintf(buf + off, sz - off, "}");
    }
    if (off + 4 < sz) snprintf(buf + off, sz - off, "]}\n");
}

static size_t xml_escape(const char *src, char *dst, size_t dst_sz) {
    size_t j = 0;
    for (size_t i = 0; src[i] && j + 7 < dst_sz; i++) {
        char c = src[i];
        if (c == '&') { memcpy(dst + j, "&amp;", 5); j += 5; }
        else if (c == '<') { memcpy(dst + j, "&lt;", 4); j += 4; }
        else if (c == '>') { memcpy(dst + j, "&gt;", 4); j += 4; }
        else if (c == '"') { memcpy(dst + j, "&quot;", 6); j += 6; }
        else if (c == '\'') { memcpy(dst + j, "&apos;", 6); j += 6; }
        else if ((unsigned char)c >= 0x20 && (unsigned char)c <= 0x7E) dst[j++] = c;
    }
    dst[j] = 0;
    return j;
}

static void format_xmltv_time(uint64_t utc_sec, char *out, size_t sz) {
    time_t t = (time_t)utc_sec;
    struct tm tm_buf;
    gmtime_r(&t, &tm_buf);
    snprintf(out, sz, "%04d%02d%02d%02d%02d%02d +0000",
        tm_buf.tm_year + 1900, tm_buf.tm_mon + 1, tm_buf.tm_mday,
        tm_buf.tm_hour, tm_buf.tm_min, tm_buf.tm_sec);
}

static char *build_epg_xml(size_t *out_len) {
    size_t cap = 65536;
    char *xml = malloc(cap);
    if (!xml) { *out_len = 0; return NULL; }
    size_t off = (size_t)snprintf(xml, cap,
        "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n"
        "<tv generator-info-name=\"dualhd-server\">\n");

    pthread_mutex_lock(&g_meta_lock);
    for (int i = 0; i < g_sub_count && off + 256 < cap; i++) {
        Subchannel *s = &g_subs[i];
        char cid[32], cname[64], esc[128];
        if (s->major > 0) snprintf(cid, sizeof(cid), "%d.%d", s->major, s->minor);
        else snprintf(cid, sizeof(cid), "p%d", s->program);
        if (s->major > 0) snprintf(cname, sizeof(cname), "%d.%d %s", s->major, s->minor, s->short_name[0] ? s->short_name : "ATSC");
        else snprintf(cname, sizeof(cname), "Program %d", s->program);
        xml_escape(cname, esc, sizeof(esc));
        off += (size_t)snprintf(xml + off, cap - off,
            "  <channel id=\"%s\"><display-name>%s</display-name></channel>\n", cid, esc);
    }
    for (int i = 0; i < MAX_EPG_EVENTS && off + 768 < cap; i++) {
        EpgEvent *ev = &g_events[i];
        if (!ev->active || !ev->title[0]) continue;
        char cid[32] = "";
        for (int k = 0; k < g_sub_count; k++) {
            if (g_subs[k].source_id == ev->source_id) {
                if (g_subs[k].major > 0) snprintf(cid, sizeof(cid), "%d.%d", g_subs[k].major, g_subs[k].minor);
                else snprintf(cid, sizeof(cid), "p%d", g_subs[k].program);
                break;
            }
        }
        if (!cid[0]) continue;
        char ts1[24], ts2[24], etitle[256], edesc[512];
        format_xmltv_time(ev->start_utc, ts1, sizeof(ts1));
        format_xmltv_time(ev->end_utc, ts2, sizeof(ts2));
        xml_escape(ev->title, etitle, sizeof(etitle));
        xml_escape(ev->desc, edesc, sizeof(edesc));
        off += (size_t)snprintf(xml + off, cap - off,
            "  <programme start=\"%s\" stop=\"%s\" channel=\"%s\">\n"
            "    <title>%s</title>\n", ts1, ts2, cid, etitle);
        if (edesc[0]) {
            off += (size_t)snprintf(xml + off, cap - off, "    <desc>%s</desc>\n", edesc);
        }
        off += (size_t)snprintf(xml + off, cap - off, "  </programme>\n");
    }
    pthread_mutex_unlock(&g_meta_lock);

    if (off + 8 < cap) off += (size_t)snprintf(xml + off, cap - off, "</tv>\n");
    *out_len = off;
    return xml;
}

static const char *WEB_UI_HTML =
"<!doctype html><html lang='en'><head><meta charset='utf-8'>"
"<meta name='viewport' content='width=device-width,initial-scale=1'>"
"<title>DualHD Router Remote</title>"
"<style>"
"body{margin:0;background:#090c11;color:#f1f5f9;font-family:system-ui,sans-serif;padding:16px}"
".wrap{max-width:620px;margin:0 auto}"
".card{background:#10151d;border:1px solid #1d2633;border-radius:12px;padding:14px;margin-bottom:12px}"
"h1{margin:0 0 4px;font-size:20px}h2{margin:0 0 8px;font-size:13px;color:#94a3b8;text-transform:uppercase;letter-spacing:.04em}"
".muted{color:#94a3b8;font-size:12px}.mono{font-family:monospace;font-size:12px}"
".row{display:flex;gap:8px;flex-wrap:wrap;align-items:center}"
"input[type=number],input[type=file]{background:#090c11;color:#f1f5f9;border:1px solid #1d2633;border-radius:8px;padding:9px;font-size:14px;flex:1;min-width:110px}"
"button,a.btn{background:#f59e0b;color:#090c11;border:0;border-radius:8px;padding:9px 14px;font-weight:700;font-size:13px;text-decoration:none;cursor:pointer;display:inline-block}"
".alt{background:#17202c;color:#f1f5f9;border:1px solid #263142}"
".grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(92px,1fr));gap:8px}"
"</style></head><body><div class='wrap'>"
"<div class='card'><h1>DualHD Router Server</h1><div class='muted' id='st'>Connecting…</div></div>"
"<div class='card'><h2>Tune ATSC 1.0 Channel (RF 2–36)</h2>"
"<div class='row'><input id='rf' type='number' min='2' max='36' placeholder='RF e.g. 29'>"
"<button onclick='tune(document.getElementById(\"rf\").value)'>Tune</button>"
"<button class='alt' onclick='fetch(\"/stop\").then(poll)'>Stop</button></div>"
"<div style='height:10px'></div><div class='row'>"
"<a class='btn' href='/live.ts'>Full Mux /live.ts</a>"
"<a class='btn alt' href='/playlist.m3u'>Playlist (.m3u)</a>"
"<a class='btn alt' href='/playlist.m3u?all=1'>All Saved (.m3u)</a>"
"<a class='btn alt' href='/epg.xml'>EPG (.xml)</a></div>"
"<div id='subs' style='display:grid;gap:8px;margin-top:10px'></div></div>"
"<div class='card'><h2>Channel Scan (Saved Offline)</h2>"
"<div class='row'>"
"<button onclick='startScan(2,36)'>Scan RF 2–36</button>"
"<button class='alt' onclick='startScan(14,36)'>Scan UHF 14–36</button>"
"<button class='alt' onclick='stopScan()'>Stop Scan</button></div>"
"<div class='muted' id='scanst' style='margin:8px 0'>No scan running</div>"
"<div id='saved' style='display:grid;gap:8px'></div></div>"
"<div class='card'><h2>Knoxville Quick Presets</h2><div class='grid'>"
"<button class='alt' onclick='tune(29,\"WKOP\")'>15 WKOP</button>"
"<button class='alt' onclick='tune(24,\"WETP\")'>2 WETP</button>"
"<button class='alt' onclick='tune(7,\"WATE\")'>6 WATE</button>"
"<button class='alt' onclick='tune(34,\"WVLT\")'>8 WVLT</button>"
"<button class='alt' onclick='tune(10,\"WBIR\")'>10 WBIR</button>"
"<button class='alt' onclick='tune(15,\"WTNZ\")'>43 WTNZ</button>"
"</div></div>"
"<div class='card'><h2>Firmware (dvb-tuner-si2157-a30-01.fw)</h2>"
"<div class='muted' style='margin-bottom:8px'>Not bundled. Upload once (11,645 bytes) — saved to /etc/dualhd.</div>"
"<div class='row'><input id='fw' type='file'><button onclick='uploadFw()'>Upload .fw</button></div>"
"<div class='mono' id='fwmsg' style='margin-top:6px'></div></div>"
"<div class='card'><h2>RTL-SDR (rtl_tcp)</h2>"
"<div class='muted'>Connect your Android rtl_tcp app to <span class='mono' id='sdr'></span></div></div>"
"</div><script>"
"document.getElementById('sdr').textContent=location.hostname+':1234';"
"function tune(rf,lbl){if(!rf)return;fetch('/tune?rf='+encodeURIComponent(rf)+(lbl?'&label='+encodeURIComponent(lbl):'')).then(poll)}"
"function startScan(a,b){fetch('/scan?start='+a+'&end='+b).then(()=>{poll();pollCh();})}"
"function stopScan(){fetch('/scan/stop').then(()=>{poll();pollCh();})}"
"function uploadFw(){const f=document.getElementById('fw').files[0];if(!f)return;"
"fetch('/upload-fw',{method:'POST',body:f}).then(r=>r.json()).then(j=>{document.getElementById('fwmsg').textContent=JSON.stringify(j);poll()})}"
"function pollCh(){fetch('/channels').then(r=>r.json()).then(c=>{"
"document.getElementById('scanst').textContent=c.scanning?"
"('Scanning RF '+c.scan_rf+' ('+c.scan_done+'/'+c.scan_total+') · '+c.count+' found…'):"
"(c.count+' saved RF channel'+(c.count===1?'':'s')+' (persisted offline)');"
"const box=document.getElementById('saved');box.innerHTML='';"
"(c.channels||[]).forEach(ch=>{const w=document.createElement('div');"
"w.style.cssText='border:1px solid #1d2633;border-radius:8px;padding:8px;background:#090c11';"
"const h=document.createElement('div');h.className='row';h.style.marginBottom='6px';"
"const tb=document.createElement('button');tb.className='alt';tb.textContent='RF '+ch.rf;"
"tb.onclick=()=>tune(ch.rf,'RF '+ch.rf);h.appendChild(tb);"
"const m=document.createElement('div');m.className='muted';"
"m.textContent=Math.round(ch.freq_hz/1e6)+' MHz · SNR '+ch.snr_db+' dB · '+ch.rssi_dbm+' dBm';h.appendChild(m);w.appendChild(h);"
"const g=document.createElement('div');g.className='row';"
"(ch.subchannels||[]).forEach(s=>{const a=document.createElement('a');a.className='btn alt';"
"a.href='/live.ts?rf='+ch.rf+'&program='+s.program;"
"a.textContent=(s.major>0?(s.major+'.'+s.minor+' '):'')+(s.name||('P'+s.program));g.appendChild(a);});"
"if(!(ch.subchannels||[]).length){const a=document.createElement('a');a.className='btn alt';"
"a.href='/live.ts?rf='+ch.rf;a.textContent='Play RF '+ch.rf;g.appendChild(a);}"
"w.appendChild(g);box.appendChild(w);});"
"}).catch(()=>{})}"
"let wasScanning=false;"
"function poll(){fetch('/status').then(r=>r.json()).then(s=>{"
"document.getElementById('st').textContent="
"(s.usb_connected?'USB OK':'No USB')+' · '+(s.fw_loaded?'FW '+s.fw_size+'B':'FW MISSING')+' · '+"
"(s.scan_running?('SCANNING RF '+s.scan_rf+' ('+s.scan_done+'/'+s.scan_total+')'):"
"(s.streaming?('RF '+s.rf+' ('+s.label+') · '+(s.locked?'LOCK':'NO LOCK')+' · SNR '+s.snr_db+' dB · '+s.rssi_dbm+' dBm · PID911:'+s.pid0911_pkts+' · EPG:'+s.epg_events+' · '+(s.bps/1e6).toFixed(2)+' Mbps'+((s.urb_ovf||s.urb_err||s.ring_skips)?(' · OVF:'+s.urb_ovf+' ERR:'+s.urb_err+' SKP:'+s.ring_skips):'')):'Idle'));"
"if(s.scan_running||wasScanning){wasScanning=!!s.scan_running;pollCh();}"
"const box=document.getElementById('subs');box.innerHTML='';"
"(s.subchannels||[]).forEach(c=>{const d=document.createElement('div');d.className='row';"
"const a=document.createElement('a');a.className='btn alt';a.href='/live.ts?program='+c.program;"
"a.textContent=(c.major>0?(c.major+'.'+c.minor+' '):'')+(c.name||('P'+c.program));d.appendChild(a);"
"const inf=document.createElement('div');inf.className='muted';inf.style.flex='1';"
"const parts=[];if(c.now&&c.now.title)parts.push('Now: '+c.now.title+(c.now.desc?' — '+c.now.desc:''));"
"if(c.next&&c.next.title)parts.push('Next: '+c.next.title);"
"inf.textContent=parts.join(' · ')||(c.video||c.audio?((c.video||'')+' '+(c.audio||'')).trim():'');d.appendChild(inf);box.appendChild(d);});"
"}).catch(()=>{})}"
"poll();pollCh();setInterval(poll,4000);"
"</script></body></html>";

static void handle_live_ts(int fd, int req_rf, int target_program) {
    if (req_rf >= 2 && req_rf <= 36 && req_rf != g_rf && !g_scan_running) {
        g_streaming = 0;
        g_ts_burst_until = 0;
        for (int w = 0; w < 15 && g_ts_hw_on && g_running; w++) sleep_ms(100);
        pthread_mutex_lock(&g_usb_lock);
        int rc = tune_rf_locked(req_rf, "", 1);
        pthread_mutex_unlock(&g_usb_lock);
        if (rc < 0) {
            send_http(fd, "500 Internal Server Error", "text/plain", "Auto-tune failed\n", 17);
            return;
        }
    }
    pthread_mutex_lock(&g_ring_lock);
    if (g_client_count >= MAX_CLIENTS) {
        pthread_mutex_unlock(&g_ring_lock);
        send_http(fd, "503 Service Unavailable", "text/plain", "Max clients reached\n", 20);
        return;
    }
    g_client_count++;
    uint64_t read_pos = g_ring_write;
    pthread_mutex_unlock(&g_ring_lock);
    if (g_rf > 0 && g_locked) g_streaming = 1;

    int sndbuf = 262144;
    setsockopt(fd, SOL_SOCKET, SO_SNDBUF, &sndbuf, sizeof(sndbuf));
    struct timeval stv = { .tv_sec = 10, .tv_usec = 0 };
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &stv, sizeof(stv));

    const char *hdr =
        "HTTP/1.1 200 OK\r\n"
        "Content-Type: video/mp2t\r\n"
        "Access-Control-Allow-Origin: *\r\n"
        "Cache-Control: no-cache\r\n"
        "Connection: close\r\n\r\n";
    if (send_all(fd, hdr, strlen(hdr)) < 0) goto done;

    uint8_t out[188 * 64];
    uint8_t filt[188 * 64];
    uint8_t allow_mask[8192];
    uint32_t cached_ver = 0;
    int have_filter = 0;
    memset(allow_mask, 0, sizeof(allow_mask));

    while (g_running) {
        pthread_mutex_lock(&g_ring_lock);
        while (g_running && read_pos == g_ring_write) {
            struct timespec ts;
            clock_gettime(CLOCK_REALTIME, &ts);
            ts.tv_sec += 1;
            pthread_cond_timedwait(&g_ring_cond, &g_ring_lock, &ts);
        }
        if (!g_running) {
            pthread_mutex_unlock(&g_ring_lock);
            break;
        }
        if (g_ring_write - read_pos > RING_SIZE) {
            read_pos = g_ring_write - (RING_SIZE / 2);
            g_ring_skips++;
        }
        size_t avail = (size_t)(g_ring_write - read_pos);
        if (avail > sizeof(out)) avail = sizeof(out);
        size_t pos = 0;
        while (pos < avail) {
            size_t off = (size_t)((read_pos + pos) % RING_SIZE);
            size_t chunk = RING_SIZE - off;
            if (chunk > avail - pos) chunk = avail - pos;
            memcpy(out + pos, g_ring + off, chunk);
            pos += chunk;
        }
        read_pos += avail;
        pthread_mutex_unlock(&g_ring_lock);

        if (target_program <= 0) {
            if (send_all(fd, out, avail) < 0) break;
        } else {
            uint32_t cur_ver = g_meta_ver;
            if (cur_ver != cached_ver) {
                memset(allow_mask, 0, sizeof(allow_mask));
                allow_mask[0x0000] = 1;
                allow_mask[0x1FFB] = 1;
                have_filter = 0;
                pthread_mutex_lock(&g_meta_lock);
                for (int i = 0; i < g_sub_count; i++) {
                    if (g_subs[i].program == target_program) {
                        if (g_subs[i].pmt_pid > 0 && g_subs[i].pmt_pid < 8192) allow_mask[g_subs[i].pmt_pid] = 1;
                        if (g_subs[i].pcr_pid > 0 && g_subs[i].pcr_pid < 8192) allow_mask[g_subs[i].pcr_pid] = 1;
                        for (int k = 0; k < g_subs[i].elem_count; k++) {
                            int ep = g_subs[i].elem_pids[k];
                            if (ep > 0 && ep < 8192) allow_mask[ep] = 1;
                        }
                        have_filter = 1;
                        break;
                    }
                }
                pthread_mutex_unlock(&g_meta_lock);
                cached_ver = cur_ver;
            }
            if (!have_filter) {
                if (send_all(fd, out, avail) < 0) break;
            } else {
                size_t flen = 0;
                for (size_t i = 0; i + 188 <= avail; i += 188) {
                    uint16_t pid = (uint16_t)(((out[i + 1] & 0x1F) << 8) | out[i + 2]);
                    if (allow_mask[pid]) {
                        memcpy(filt + flen, out + i, 188);
                        flen += 188;
                    }
                }
                if (flen > 0 && send_all(fd, filt, flen) < 0) break;
            }
        }
    }

done:
    pthread_mutex_lock(&g_ring_lock);
    g_client_count--;
    pthread_mutex_unlock(&g_ring_lock);
}

static void *client_thread(void *arg) {
    int fd = (int)(intptr_t)arg;
    struct timeval tv = { .tv_sec = 10, .tv_usec = 0 };
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, sizeof(tv));

    char req[4096];
    ssize_t n = 0;
    while ((size_t)n < sizeof(req) - 1) {
        ssize_t r = recv(fd, req + n, sizeof(req) - 1 - (size_t)n, 0);
        if (r <= 0) break;
        n += r;
        req[n] = 0;
        if (strstr(req, "\r\n\r\n")) break;
    }
    if (n <= 0) {
        close(fd);
        return NULL;
    }
    req[n] = 0;

    char method[16] = "", path[256] = "";
    sscanf(req, "%15s %255s", method, path);
    char *q = strchr(path, '?');
    char *query = NULL;
    if (q) { *q = 0; query = q + 1; }

    if (strcmp(path, "/") == 0) {
        send_http(fd, "200 OK", "text/html; charset=utf-8", WEB_UI_HTML, strlen(WEB_UI_HTML));
    } else if (strcmp(path, "/status") == 0) {
        char json[8192];
        build_status_json(json, sizeof(json));
        send_http(fd, "200 OK", "application/json", json, strlen(json));
    } else if (strcmp(path, "/tune") == 0) {
        if (g_scan_running) {
            const char *err = "{\"ok\":false,\"error\":\"Channel scan in progress — stop scan first\"}\n";
            send_http(fd, "409 Conflict", "application/json", err, strlen(err));
        } else {
            char rf_str[16] = "", lbl[48] = "", ns_str[8] = "";
            get_query_param(query, "rf", rf_str, sizeof(rf_str));
            get_query_param(query, "label", lbl, sizeof(lbl));
            get_query_param(query, "nostream", ns_str, sizeof(ns_str));
            int start_stream = (atoi(ns_str) == 1) ? 0 : 1;
            int rf = atoi(rf_str);
            if (rf < 2 || rf > 36) {
                const char *err = "{\"ok\":false,\"error\":\"rf must be 2..36\"}\n";
                send_http(fd, "400 Bad Request", "application/json", err, strlen(err));
            } else {
                pthread_mutex_lock(&g_usb_lock);
                int rc = tune_rf_locked(rf, lbl, start_stream);
                pthread_mutex_unlock(&g_usb_lock);
                if (rc == 0) {
                    char json[8192];
                    build_status_json(json, sizeof(json));
                    send_http(fd, "200 OK", "application/json", json, strlen(json));
                } else {
                    char err[160];
                    snprintf(err, sizeof(err), "{\"ok\":false,\"code\":%d,\"error\":\"%s\"}\n",
                        rc,
                        rc == -2 ? "USB WinTV-dualHD not found" :
                        rc == -3 ? "Firmware missing or failed to flash" : "Tune failed");
                    send_http(fd, "500 Internal Server Error", "application/json", err, strlen(err));
                }
            }
        }
    } else if (strcmp(path, "/scan") == 0) {
        char s_str[8] = "", e_str[8] = "";
        get_query_param(query, "start", s_str, sizeof(s_str));
        get_query_param(query, "end", e_str, sizeof(e_str));
        if (!g_scan_running) {
            g_scan_start_rf = s_str[0] ? atoi(s_str) : 2;
            g_scan_end_rf = e_str[0] ? atoi(e_str) : 36;
            g_scan_cancel = 0;
            g_scan_running = 1;
            pthread_t sth;
            pthread_attr_t sattr;
            pthread_attr_init(&sattr);
            pthread_attr_setdetachstate(&sattr, PTHREAD_CREATE_DETACHED);
            pthread_attr_setstacksize(&sattr, 128 * 1024);
            if (pthread_create(&sth, &sattr, scan_thread, NULL) != 0) {
                g_scan_running = 0;
            }
            pthread_attr_destroy(&sattr);
        }
        char *cbuf = malloc(16384);
        if (cbuf) {
            int cl = build_channels_json(cbuf, 16384);
            send_http(fd, "200 OK", "application/json", cbuf, (size_t)cl);
            free(cbuf);
        }
    } else if (strcmp(path, "/scan/stop") == 0) {
        if (g_scan_running) g_scan_cancel = 1;
        char *cbuf = malloc(16384);
        if (cbuf) {
            int cl = build_channels_json(cbuf, 16384);
            send_http(fd, "200 OK", "application/json", cbuf, (size_t)cl);
            free(cbuf);
        }
    } else if (strcmp(path, "/channels") == 0) {
        char *cbuf = malloc(16384);
        if (cbuf) {
            int cl = build_channels_json(cbuf, 16384);
            send_http(fd, "200 OK", "application/json", cbuf, (size_t)cl);
            free(cbuf);
        } else {
            send_http(fd, "500 Internal Server Error", "text/plain", "Out of memory\n", 14);
        }
    } else if (strcmp(path, "/stop") == 0) {
        g_scan_cancel = 1;
        pthread_mutex_lock(&g_usb_lock);
        g_streaming = 0;
        if (g_dev) { set_ts_capture(0); set_led(0); }
        g_bps = 0;
        pthread_mutex_unlock(&g_usb_lock);
        char json[8192];
        build_status_json(json, sizeof(json));
        send_http(fd, "200 OK", "application/json", json, strlen(json));
    } else if (strcmp(path, "/epg.xml") == 0) {
        if (g_epg_count == 0 && g_streaming) g_epg_until = now_ms() + 25000ULL;
        size_t xlen = 0;
        char *xml = build_epg_xml(&xlen);
        if (xml) {
            send_http(fd, "200 OK", "application/xml; charset=utf-8", xml, xlen);
            free(xml);
        } else {
            send_http(fd, "500 Internal Server Error", "text/plain", "Out of memory\n", 14);
        }
    } else if (strcmp(path, "/playlist.m3u") == 0) {
        char host[128] = "192.168.8.1:8088", all_str[8] = "";
        get_query_param(query, "all", all_str, sizeof(all_str));
        int want_all = (atoi(all_str) == 1);
        char *hp = strcasestr(req, "\r\nHost:");
        if (hp) {
            hp += 7;
            while (*hp == ' ') hp++;
            size_t i = 0;
            while (*hp && *hp != '\r' && *hp != '\n' && i + 1 < sizeof(host)) host[i++] = *hp++;
            host[i] = 0;
        }
        char *m3u = malloc(16384);
        if (!m3u) {
            send_http(fd, "500 Internal Server Error", "text/plain", "Out of memory\n", 14);
        } else {
            size_t moff = (size_t)snprintf(m3u, 16384, "#EXTM3U url-tvg=\"http://%s/epg.xml\"\n", host);
            if (want_all && g_scanned_count > 0) {
                pthread_mutex_lock(&g_scan_lock);
                for (int i = 0; i < g_scanned_count && moff + 220 < 16384; i++) {
                    ScannedChannel *ch = &g_scanned[i];
                    if (ch->sub_count > 0) {
                        for (int k = 0; k < ch->sub_count && moff + 220 < 16384; k++) {
                            ScannedSub *s = &ch->subs[k];
                            if (s->major > 0) {
                                moff += (size_t)snprintf(m3u + moff, 16384 - moff,
                                    "#EXTINF:-1 tvg-id=\"%d.%d\",%d.%d %s (RF %d)\nhttp://%s/live.ts?rf=%d&program=%d\n",
                                    s->major, s->minor, s->major, s->minor, s->short_name[0] ? s->short_name : "ATSC",
                                    ch->rf, host, ch->rf, s->program);
                            } else {
                                moff += (size_t)snprintf(m3u + moff, 16384 - moff,
                                    "#EXTINF:-1 tvg-id=\"p%d\",RF %d P%d\nhttp://%s/live.ts?rf=%d&program=%d\n",
                                    s->program, ch->rf, s->program, host, ch->rf, s->program);
                            }
                        }
                    } else {
                        moff += (size_t)snprintf(m3u + moff, 16384 - moff,
                            "#EXTINF:-1,RF %d\nhttp://%s/live.ts?rf=%d\n", ch->rf, host, ch->rf);
                    }
                }
                pthread_mutex_unlock(&g_scan_lock);
            } else {
                pthread_mutex_lock(&g_meta_lock);
                if (g_sub_count > 0) {
                    for (int i = 0; i < g_sub_count && moff + 192 < 16384; i++) {
                        Subchannel *s = &g_subs[i];
                        if (s->major > 0) {
                            moff += (size_t)snprintf(m3u + moff, 16384 - moff,
                                "#EXTINF:-1 tvg-id=\"%d.%d\",%d.%d %s\nhttp://%s/live.ts?program=%d\n",
                                s->major, s->minor, s->major, s->minor, s->short_name[0] ? s->short_name : "ATSC", host, s->program);
                        } else {
                            moff += (size_t)snprintf(m3u + moff, 16384 - moff,
                                "#EXTINF:-1 tvg-id=\"p%d\",Program %d\nhttp://%s/live.ts?program=%d\n",
                                s->program, s->program, host, s->program);
                        }
                    }
                } else {
                    snprintf(m3u + moff, 16384 - moff,
                        "#EXTINF:-1,DualHD Live (%s)\nhttp://%s/live.ts\n",
                        g_label[0] ? g_label : "ATSC", host);
                }
                pthread_mutex_unlock(&g_meta_lock);
            }
            send_http(fd, "200 OK", "audio/x-mpegurl", m3u, strlen(m3u));
            free(m3u);
        }
    } else if (strcmp(path, "/live.ts") == 0) {
        char rf_str[16] = "", prog_str[16] = "";
        get_query_param(query, "rf", rf_str, sizeof(rf_str));
        get_query_param(query, "program", prog_str, sizeof(prog_str));
        int req_rf = rf_str[0] ? atoi(rf_str) : 0;
        int target_prog = prog_str[0] ? atoi(prog_str) : 0;
        handle_live_ts(fd, req_rf, target_prog);
    } else if (strcmp(path, "/upload-fw") == 0 && strcmp(method, "POST") == 0) {
        size_t clen = 0;
        char *cp = strcasestr(req, "\r\nContent-Length:");
        if (cp) clen = (size_t)strtoul(cp + 17, NULL, 10);
        char *body_start = strstr(req, "\r\n\r\n");
        if (!body_start || clen == 0 || clen > MAX_FW_SIZE || (clen % 17) != 0) {
            const char *err = "{\"ok\":false,\"error\":\"Invalid fw size (must be multiple of 17, e.g. 11645 bytes)\"}\n";
            send_http(fd, "400 Bad Request", "application/json", err, strlen(err));
        } else {
            body_start += 4;
            size_t already = (size_t)((req + n) - body_start);
            uint8_t *fw = malloc(clen);
            if (fw) {
                if (already > clen) already = clen;
                memcpy(fw, body_start, already);
                size_t got = already;
                while (got < clen) {
                    ssize_t r = recv(fd, fw + got, clen - got, 0);
                    if (r <= 0) break;
                    got += (size_t)r;
                }
                if (got == clen) {
                    mkdir("/etc/dualhd", 0755);
                    FILE *fp = fopen(g_fw_path, "wb");
                    if (fp) {
                        fwrite(fw, 1, clen, fp);
                        fclose(fp);
                        load_fw_file();
                        char ok[128];
                        snprintf(ok, sizeof(ok), "{\"ok\":true,\"fw_size\":%zu}\n", clen);
                        send_http(fd, "200 OK", "application/json", ok, strlen(ok));
                    } else {
                        const char *err = "{\"ok\":false,\"error\":\"write failed\"}\n";
                        send_http(fd, "500 Internal Server Error", "application/json", err, strlen(err));
                    }
                } else {
                    const char *err = "{\"ok\":false,\"error\":\"truncated upload\"}\n";
                    send_http(fd, "400 Bad Request", "application/json", err, strlen(err));
                }
                free(fw);
            }
        }
    } else {
        send_http(fd, "404 Not Found", "text/plain", "Not found\n", 10);
    }

    close(fd);
    return NULL;
}

int main(int argc, char **argv) {
    int opt;
    while ((opt = getopt(argc, argv, "p:f:")) != -1) {
        if (opt == 'p') g_port = atoi(optarg);
        else if (opt == 'f') snprintf(g_fw_path, sizeof(g_fw_path), "%s", optarg);
    }

    signal(SIGINT, on_signal);
    signal(SIGTERM, on_signal);
    signal(SIGPIPE, SIG_IGN);

    if (libusb_init(&g_usb_ctx) < 0) {
        fprintf(stderr, "[usb] libusb_init failed\n");
        return 1;
    }

    load_fw_file();
    load_scanned_channels();
    pthread_mutex_lock(&g_usb_lock);
    open_usb_locked();
    pthread_mutex_unlock(&g_usb_lock);

    pthread_t reader;
    pthread_create(&reader, NULL, usb_reader_thread, NULL);

    int srv = socket(AF_INET, SOCK_STREAM, 0);
    if (srv < 0) {
        perror("socket");
        return 1;
    }
    int yes = 1;
    setsockopt(srv, SOL_SOCKET, SO_REUSEADDR, &yes, sizeof(yes));

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = INADDR_ANY;
    addr.sin_port = htons((uint16_t)g_port);

    if (bind(srv, (struct sockaddr *)&addr, sizeof(addr)) < 0 || listen(srv, 12) < 0) {
        perror("bind/listen");
        return 1;
    }

    fprintf(stderr, "[http] dualhd-server listening on :%d (fw=%s)\n", g_port, g_fw_path);

    while (g_running) {
        struct sockaddr_in cli;
        socklen_t clen = sizeof(cli);
        int cfd = accept(srv, (struct sockaddr *)&cli, &clen);
        if (cfd < 0) {
            if (errno == EINTR) continue;
            break;
        }
        pthread_t th;
        pthread_attr_t attr;
        pthread_attr_init(&attr);
        pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
        pthread_attr_setstacksize(&attr, 128 * 1024); /* lean stack for 128 MB RAM */
        pthread_create(&th, &attr, client_thread, (void *)(intptr_t)cfd);
        pthread_attr_destroy(&attr);
    }

    close(srv);
    g_running = 0;
    pthread_join(reader, NULL);
    pthread_mutex_lock(&g_usb_lock);
    close_usb_locked();
    pthread_mutex_unlock(&g_usb_lock);
    free(g_fw_bytes);
    libusb_exit(g_usb_ctx);
    return 0;
}
