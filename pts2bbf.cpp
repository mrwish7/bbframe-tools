#include<iostream>
#include<fstream>
#include<string.h>
#include<stdlib.h>
#include<stdio.h>
#include<vector>

using namespace std;

/*
 * pts2bbf - extract BBFrames from a (pseudo) transport stream.
 *
 * Output (stdout) is a sequence of: 0xB8, 10-byte BBHeader, data field.
 * This is what bbfudpdecap / bbfedi2eti expect on their input.
 *
 * Two input encapsulations are supported:
 *
 *  dd      Digital Devices pseudo-TS (PID 0x010e = 270, or 0x0118 = 280 on Windows).
 *          See https://github.com/DigitalDevices/dddvb/blob/master/docs/bbframes
 *          Byte 7 of each TS packet holds the number of valid bytes, and 0xB8 at
 *          byte 8 marks the start of a BBFrame.
 *
 *  framed  BBFrames carried as units in plain TS payload (seen on PID 0x0200 = 512).
 *          PUSI is set on the packet where a unit starts and the first payload
 *          byte is a pointer to it. Each unit is:
 *              12-byte vendor header | BBFrame data field (GSE) | CRC-32 (MPEG-2)
 *          with the CRC covering header + data field. The last TS packet is
 *          filled with 0xFF stuffing. Units that fail the CRC are dropped.
 *          The vendor header is replaced with 0xB8 + a synthesized BBHeader whose
 *          DFL covers data field + CRC (bbfudpdecap skips the last 4 bytes as crc32).
 */

enum Format { FMT_DD, FMT_FRAMED };

static const int MAX_PIDS = 8;
static const size_t FRAMED_HDR_LEN = 12;	// vendor header after the pointer field
static const size_t FRAMED_MAX_UNIT = 16384;	// runaway guard
static const size_t MAX_DF = 7274 + 4;		// largest DVB-S2 Kbch/8 + CRC

struct PidState {
	int pid;
	Format fmt;
	// framed mode
	vector<unsigned char> buf;
	bool active;
	int lastcc;
	unsigned long ok, crcerr, ccerr;
};

static PidState pids[MAX_PIDS];
static int npids = 0;
static ostream* outbuf;
static unsigned int crctab[256];

static void crc32_init() {
	for (unsigned int i = 0; i < 256; i++) {
		unsigned int c = i << 24;
		for (int k = 0; k < 8; k++)
			c = (c & 0x80000000) ? (c << 1) ^ 0x04C11DB7 : (c << 1);
		crctab[i] = c;
	}
}

static inline unsigned int crc32_step(unsigned int c, unsigned char x) {
	return (c << 8) ^ crctab[((c >> 24) ^ x) & 0xff];
}

static unsigned char crc8(const unsigned char* d, int n) {
	unsigned char c = 0;
	for (int i = 0; i < n; i++)
		for (int b = 7; b >= 0; b--) {
			int fb = ((c >> 7) & 1) ^ ((d[i] >> b) & 1);
			c <<= 1;
			if (fb) c ^= 0xD5;
		}
	return c;
}

static void handle_dd(const unsigned char* p) {
	int len = p[7];
	if (p[8] == 0xb8) { //START INDICATOR
		if (len > 0 && len <= 188 - 8)
			outbuf->write((const char*)&p[8], len);
	} else {
		if (len > 1 && len - 1 <= 188 - 9)
			outbuf->write((const char*)&p[9], len - 1);
	}
}

/*
 * Find the end of the unit: strip the 0xFF stuffing, then extend byte by byte
 * until the CRC-32 residue over [0, end) is zero. Extending covers a CRC (or
 * data) that itself ends in 0xFF. Returns 0 if no valid end is found.
 */
static size_t framed_unit_end(const vector<unsigned char>& u) {
	size_t end = u.size();
	while (end > FRAMED_HDR_LEN + 4 && u[end - 1] == 0xff) end--;
	if (end <= FRAMED_HDR_LEN + 4) return 0;
	unsigned int c = 0xffffffff;
	for (size_t i = 0; i < end; i++) c = crc32_step(c, u[i]);
	while (true) {
		if (c == 0) return end;
		if (end >= u.size()) return 0;
		c = crc32_step(c, u[end++]);
	}
}

static void emit_framed(PidState& s, bool at_eof) {
	vector<unsigned char>& u = s.buf;
	size_t end = framed_unit_end(u);
	if (end == 0) {
		if (!at_eof) s.crcerr++;	// a unit cut off at EOF is not corruption
		return;
	}
	size_t dlen = end - FRAMED_HDR_LEN;	// data field + 4-byte CRC
	if (dlen > MAX_DF) { s.crcerr++; return; }
	s.ok++;
	unsigned int dfl = dlen * 8;
	unsigned char h[11];
	h[0] = 0xb8;			// sync, as in DD format
	if (crc8(&u[2], 9) == u[11]) {	// bytes 2..11 of vendor header hold the real BBHeader
		memcpy(&h[1], &u[2], 10);
	} else {
		h[1] = 0x72;		// fallback: generic continuous (GSE), SIS, CCM
		h[2] = 0x00;		// MATYPE-2
		h[3] = 0; h[4] = 0;	// UPL
		h[7] = 0;		// SYNC
		h[8] = 0; h[9] = 0;	// SYNCD
	}
	h[5] = dfl >> 8; h[6] = dfl & 0xff;	// DFL (bits)
	h[10] = crc8(&h[1], 9);
	outbuf->write((const char*)h, 11);
	outbuf->write((const char*)&u[FRAMED_HDR_LEN], dlen);
}

static void drop_unit(PidState& s) {
	s.active = false;
	s.buf.clear();
}

static void append(PidState& s, const unsigned char* d, int n) {
	if (!s.active || n <= 0) return;
	s.buf.insert(s.buf.end(), d, d + n);
	if (s.buf.size() > FRAMED_MAX_UNIT) drop_unit(s);
}

static void handle_framed(PidState& s, const unsigned char* p) {
	int afc = (p[3] >> 4) & 3;
	int cc = p[3] & 0x0f;
	if (p[1] & 0x80) {				// transport error indicator
		if (s.active) s.ccerr++;
		drop_unit(s);
		return;
	}
	if (!(afc & 1)) return;				// no payload
	if (s.lastcc >= 0) {
		if (cc == s.lastcc) return;		// duplicate packet
		if (cc != ((s.lastcc + 1) & 0x0f)) {	// lost packets
			if (s.active) s.ccerr++;
			drop_unit(s);
		}
	}
	s.lastcc = cc;

	int off = 4;
	if (afc == 3) off += 1 + p[4];
	if (off >= 188) return;
	const unsigned char* pl = p + off;
	int plen = 188 - off;

	if (!(p[1] & 0x40)) {			// continuation packet
		append(s, pl, plen);
		return;
	}
	// PUSI: pointer field, tail of the previous unit, then the new unit
	int ptr = pl[0];
	if (1 + ptr >= plen) { drop_unit(s); return; }
	append(s, pl + 1, ptr);
	if (s.active) emit_framed(s, false);
	s.buf.clear();
	s.active = true;
	append(s, pl + 1 + ptr, plen - 1 - ptr);
}

static void add_pid(int pid, Format fmt) {
	if (npids >= MAX_PIDS) {
		fprintf(stderr, "Too many PIDs (max %d)\n", MAX_PIDS);
		exit(1);
	}
	PidState& s = pids[npids++];
	s.pid = pid;
	s.fmt = fmt;
	s.active = false;
	s.lastcc = -1;
	s.ok = s.crcerr = s.ccerr = 0;
}

static void usage(const char* prog) {
	fprintf(stderr,
		"Usage: %s [-pid N]... [-format dd|framed] [-q]\n"
		"  Reads a TS from stdin, writes BBFrames (0xB8 + BBHeader + data field) to stdout.\n"
		"  -pid N      PID to decapsulate, decimal or 0x hex. May be repeated.\n"
		"  -format F   force the format for all given PIDs:\n"
		"                dd     = Digital Devices pseudo-TS\n"
		"                framed = PUSI-delimited units with CRC-32 (PID 512 style)\n"
		"              Default: framed for PID 512 (0x200), dd for anything else.\n"
		"  -q          don't print framed-mode statistics to stderr at the end\n"
		"  With no -pid: 270 and 280 (dd) and 512 (framed).\n", prog);
}

int main(int argc, char** argv) {
	ios::sync_with_stdio(false);
	outbuf = &cout;
	crc32_init();

	int want[MAX_PIDS];
	int nwant = 0;
	int forced = -1;
	bool quiet = false;
	for (int a = 1; a < argc; a++) {
		if ((!strcmp(argv[a], "-pid") || !strcmp(argv[a], "--pid")) && a + 1 < argc) {
			char* endp;
			long v = strtol(argv[++a], &endp, 0);
			if (*endp || v < 0 || v > 0x1fff || nwant >= MAX_PIDS) { usage(argv[0]); return 1; }
			want[nwant++] = (int)v;
		} else if ((!strcmp(argv[a], "-format") || !strcmp(argv[a], "--format")) && a + 1 < argc) {
			a++;
			if (!strcmp(argv[a], "dd")) forced = FMT_DD;
			else if (!strcmp(argv[a], "framed")) forced = FMT_FRAMED;
			else { usage(argv[0]); return 1; }
		} else if (!strcmp(argv[a], "-q")) {
			quiet = true;
		} else {
			usage(argv[0]);
			return 1;
		}
	}
	if (nwant == 0) {
		want[nwant++] = 0x010e;
		want[nwant++] = 0x0118;
		want[nwant++] = 0x0200;
	}
	for (int k = 0; k < nwant; k++) {
		Format f = forced >= 0 ? (Format)forced : (want[k] == 0x0200 ? FMT_FRAMED : FMT_DD);
		add_pid(want[k], f);
	}

	const int tssize = 200;
	unsigned char* packets = new unsigned char[tssize * 188];
	while (1) {
		cin.read((char*)packets, tssize * 188);
		streamsize got = cin.gcount();
		int n = got / 188;
		for (int i = 0; i < n; i++) {
			const unsigned char* p = packets + i * 188;
			if (p[0] != 0x47) continue;
			int pid = ((p[1] & 0x1f) << 8) | p[2];
			for (int k = 0; k < npids; k++) {
				if (pids[k].pid != pid) continue;
				if (pids[k].fmt == FMT_DD) handle_dd(p);
				else handle_framed(pids[k], p);
				break;
			}
		}
		if (got < tssize * 188) break;
	}
	for (int k = 0; k < npids; k++) {
		PidState& s = pids[k];
		if (s.fmt != FMT_FRAMED) continue;
		if (s.active) emit_framed(s, true);
		if (!quiet && (s.ok || s.crcerr || s.ccerr))
			fprintf(stderr, "pts2bbf: PID %d: %lu frames ok, %lu dropped (CRC), %lu dropped (lost/errored packets)\n",
				s.pid, s.ok, s.crcerr, s.ccerr);
	}
	outbuf->flush();
	delete[] packets;
	return 0;
}
