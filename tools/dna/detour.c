/* detour.c - streaming decoder of Detour token streams (version 1), the word format of the Superpermutation Almanac.

   A port to C of the decoder in the Almanac's Rust tool `detour` (src/stream.rs, src/order.rs, src/varint.rs),
   Copyright (c) 2026 Jay Pantone, MIT License (the notice is below and in NOTICE). The format is described at
   https://superpermutations.com/format.txt. This file only decodes; the Rust tool also encodes.

   usage:  detour [--limit L] < TOKENS > word.txt
     stdin   the token stream: the inside of a .detour file's xz container (the caller decompresses it and refuses
             anything after the xz stream)
     --limit stop after L letters (exit 0; a test of the plumbing)
   The letters are the bytes of the header's alphabet, with no newline. At the end one JSON line goes to stderr:
     {"n":N,"alphabet":"...","length":L,"trailer":"<64 hex>","tokens":T,"starts":S,"literal_bytes":B}
   "trailer" is the SHA-256 the file states for its word; the caller compares it with the SHA-256 of the letters it
   read (this decoder computes no hash).
   Exit 0: decoded; 1: malformed stream (reason on stderr; discard what was written); 2: write error.

   The grammar (every integer an unsigned LEB128 varint in its shortest form, at most 10 bytes):
     stream  = "Detour" version (the byte 1) n (one byte, 2..16) alphabet (n bytes, strictly increasing) token* trailer
     token   = G code ...    G = the number of default steps before the code
       code 0 END, 1 START (n bytes, a permutation of the alphabet: the new window), 2 LIT (length >= 1, then that
       many bytes, copied), 3 + s a step of weight k and rank r, s = 1! + ... + (k-1)! + r
     trailer = the SHA-256 of the decoded word (32 bytes); nothing may follow.
   The default rule keeps a counter c_k per weight k; the default step has the least k with c_k < n - k and rank 0;
   it adds 1 to c_k and sets the counters below k to 0; START and a step token set every counter to 0. A step of
   weight k and rank r drops the window's first k letters and appends the ordering of rank r of them, where the
   reference order (rank 0) is the dropped letters reversed.

   MIT License (of the Rust original)

   Copyright (c) 2026 Jay Pantone

   Permission is hereby granted, free of charge, to any person obtaining a copy of this software and associated
   documentation files (the "Software"), to deal in the Software without restriction, including without limitation the
   rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell copies of the Software, and to permit
   persons to whom the Software is furnished to do so, subject to the following conditions:

   The above copyright notice and this permission notice shall be included in all copies or substantial portions of the
   Software.

   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE
   WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR
   COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
   OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

#define MAX_N 16

static uint64_t offset_in;            /* bytes of the token stream read so far */
static uint64_t token_at;             /* where the current token began */
static uint64_t length, limit = UINT64_MAX;

static void die(const char *m) {
    fprintf(stderr, "detour: corrupt at byte %llu of the token stream: %s\n", (unsigned long long)token_at, m);
    exit(1);
}

static void die_header(const char *m) {
    fprintf(stderr, "detour: bad header: %s\n", m);
    exit(1);
}

/* ---- input */
static unsigned char ibuf[1 << 16];
static size_t ilen, ipos;

static int getb(void) {
    if (ipos == ilen) {
        ilen = fread(ibuf, 1, sizeof ibuf, stdin);
        ipos = 0;
        if (ilen == 0) return -1;
    }
    offset_in++;
    return ibuf[ipos++];
}

static int byte_or_die(void) {
    int b = getb();
    if (b < 0) die("the stream ends early");
    return b;
}

static uint64_t varint(void) {
    uint64_t v = 0;
    for (int i = 0; i < 10; i++) {
        int b = byte_or_die();
        uint64_t bits = (uint64_t)(b & 0x7f);
        if (i == 9 && bits > 1) die("a varint is too long");
        v |= bits << (7 * i);
        if (!(b & 0x80)) {
            if (b == 0 && i > 0) die("a varint is not in its shortest form");
            return v;
        }
    }
    die("a varint is too long");
    return 0;
}

/* ---- output */
static unsigned char obuf[1 << 20];
static size_t olen;

static void flush_out(void) {
    if (olen && fwrite(obuf, 1, olen, stdout) != olen) exit(2);
    olen = 0;
}

static void finish_limit(void) {
    flush_out();
    fflush(stdout);
    exit(0);
}

static void out_bytes(const unsigned char *p, size_t k) {
    if (length + k > limit) {                  /* --limit: write up to the limit, then stop */
        size_t part = (size_t)(limit - length);
        for (size_t i = 0; i < part; i++) {
            obuf[olen++] = p[i];
            if (olen == sizeof obuf) flush_out();
        }
        length += part;
        finish_limit();
    }
    if (olen + k > sizeof obuf) flush_out();
    memcpy(obuf + olen, p, k);
    olen += k;
    length += k;
}

/* ---- the walk */
static int n;
static unsigned char alpha[MAX_N];
static int ids[256];
static unsigned char w[MAX_N];          /* the window */
static int have_window;
static uint64_t c[MAX_N + 1];          /* the level counters of the default rule */
static uint64_t OFFSET[22];            /* OFFSET[k] = 1! + ... + (k-1)! */
static uint64_t tokens, starts, literal_bytes;

static void levels_reset(void) { memset(c, 0, sizeof c); }

static int default_weight(void) {        /* the least k with c_k < n - k, or 0 */
    for (int k = 1; k < n; k++)
        if (c[k] < (uint64_t)(n - k)) return k;
    return 0;
}

/* the window after a step of weight k whose new letters are nw[0..k-1] */
static void shift_in(int k, const unsigned char *nw) {
    unsigned char t[MAX_N];
    memcpy(t, nw, (size_t)k);
    memmove(w, w + k, (size_t)(n - k));
    memcpy(w + n - k, t, (size_t)k);
}

/* gap default steps from the window, writing their letters */
static void default_steps(uint64_t gap) {
    uint64_t ones = (uint64_t)(n - 1);
    while (gap > 0) {
        if (c[1] < ones) {                     /* a run of weight-1 steps: the window's first m letters, rotated */
            uint64_t m64 = ones - c[1];
            if (m64 > gap) m64 = gap;
            int m = (int)m64;
            out_bytes(w, (size_t)m);
            unsigned char t[MAX_N];
            memcpy(t, w, (size_t)m);
            memmove(w, w + m, (size_t)(n - m));
            memcpy(w + n - m, t, (size_t)m);
            c[1] += m64;
            gap -= m64;
        } else {
            int k = 0;
            for (int j = 2; j < n; j++)
                if (c[j] < (uint64_t)(n - j)) { k = j; break; }
            if (k == 0) die("a default step where every level is finished");
            unsigned char nw[MAX_N];
            for (int j = 0; j < k; j++) nw[j] = w[k - 1 - j];      /* the first k letters, reversed */
            out_bytes(nw, (size_t)k);
            shift_in(k, nw);
            c[k]++;
            for (int j = 1; j < k; j++) c[j] = 0;
            gap--;
        }
    }
}

/* the ordering of rank r of removed[0..k-1] (reference: removed reversed) into out; 0 if r >= k! */
static int unrank(const unsigned char *removed, int k, uint64_t r, unsigned char *out) {
    unsigned char ref[MAX_N];
    int digits[MAX_N];
    uint64_t f = 1;
    for (int j = 2; j <= k; j++) f *= (uint64_t)j;
    if (r >= f) return 0;
    for (int j = 0; j < k; j++) ref[j] = removed[k - 1 - j];
    for (int j = k - 1; j >= 0; j--) {
        uint64_t base = (uint64_t)(k - j);
        digits[j] = (int)(r % base);
        r /= base;
    }
    int left = k;
    for (int j = 0; j < k; j++) {
        int d = digits[j];
        out[j] = ref[d];
        memmove(ref + d, ref + d + 1, (size_t)(left - d - 1));
        left--;
    }
    return 1;
}

static void json_alpha(void) {
    for (int i = 0; i < n; i++) {
        unsigned char b = alpha[i];
        if (b == '"' || b == '\\') fprintf(stderr, "\\%c", b);
        else if (b >= 0x20 && b <= 0x7e) fputc(b, stderr);
        else fprintf(stderr, "\\u%04x", b);
    }
}

int main(int argc, char **argv) {
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--limit") && i + 1 < argc) {
            char *end;
            limit = strtoull(argv[++i], &end, 10);
            if (*end) { fprintf(stderr, "detour: bad --limit\n"); return 1; }
        } else {
            fprintf(stderr, "usage: detour [--limit L] < TOKENS > word\n");
            return 1;
        }
    }
#ifdef _WIN32
    _setmode(_fileno(stdin), _O_BINARY);
    _setmode(_fileno(stdout), _O_BINARY);
#endif
    {
        uint64_t f = 1;
        OFFSET[1] = 0;
        for (int k = 1; k < 21; k++) {
            f *= (uint64_t)k;                  /* k! */
            OFFSET[k + 1] = OFFSET[k] + f;
        }
    }
    static const char MAGIC[6] = {'D', 'e', 't', 'o', 'u', 'r'};
    for (int i = 0; i < 6; i++) {
        int b = getb();
        if (b < 0 || b != (unsigned char)MAGIC[i]) {
            fprintf(stderr, "detour: not a Detour file (it does not start with the bytes Detour)\n");
            return 1;
        }
    }
    int ver = getb();
    if (ver < 0) die_header("the stream ends in the header");
    if (ver != 1) { fprintf(stderr, "detour: bad header: the version byte is %d, not 1\n", ver); return 1; }
    n = getb();
    if (n < 0) die_header("the stream ends in the header");
    if (n < 2 || n > MAX_N) { fprintf(stderr, "detour: bad header: n must be from 2 to %d, not %d\n", MAX_N, n); return 1; }
    for (int i = 0; i < 256; i++) ids[i] = -1;
    for (int i = 0; i < n; i++) {
        int b = getb();
        if (b < 0) die_header("the stream ends in the header");
        alpha[i] = (unsigned char)b;
        if (i > 0 && alpha[i] == alpha[i - 1]) die_header("the alphabet repeats a byte");
        if (i > 0 && alpha[i] < alpha[i - 1]) die_header("the alphabet bytes are not in increasing order");
        ids[b] = i;
    }

    for (;;) {
        token_at = offset_in;
        uint64_t gap = varint();
        uint64_t code = varint();
        if (gap > 0 && !have_window) die("default steps with no current window");
        if (gap > 0) default_steps(gap);
        if (code == 0) break;                                  /* END */
        if (code == 1) {                                       /* START */
            unsigned char s[MAX_N];
            int seen[MAX_N] = {0};
            for (int i = 0; i < n; i++) {
                int b = byte_or_die();
                if (ids[b] < 0 || seen[ids[b]]) die("START is not a permutation of the alphabet");
                seen[ids[b]] = 1;
                s[i] = (unsigned char)b;
            }
            out_bytes(s, (size_t)n);
            memcpy(w, s, (size_t)n);
            have_window = 1;
            levels_reset();
            starts++;
            tokens++;
            continue;
        }
        if (code == 2) {                                       /* LIT */
            uint64_t len = varint();
            if (len == 0) die("an empty literal");
            for (uint64_t i = 0; i < len; i++) {
                unsigned char b = (unsigned char)byte_or_die();
                out_bytes(&b, 1);
            }
            have_window = 0;
            literal_bytes += len;
            tokens++;
            continue;
        }
        uint64_t s = code - 3;                                 /* a step token */
        int k = 1;
        for (int j = 21; j >= 1; j--)
            if (OFFSET[j] <= s) { k = j; break; }
        uint64_t r = s - OFFSET[k];
        if (!have_window) die("a step with no current window");
        if (k > n) {
            char m[64];
            snprintf(m, sizeof m, "a step of weight %d with n = %d", k, n);
            die(m);
        }
        if (default_weight() == k && r == 0) die("a step token equal to the default step");
        unsigned char nw[MAX_N];
        if (!unrank(w, k, r, nw)) die("a rank out of range");
        out_bytes(nw, (size_t)k);
        shift_in(k, nw);
        levels_reset();                                        /* after a detour the construction starts again */
        tokens++;
    }
    unsigned char digest[32];
    for (int i = 0; i < 32; i++) digest[i] = (unsigned char)byte_or_die();
    token_at = offset_in;
    if (getb() >= 0) die("data follows the end of the Detour stream");
    flush_out();
    if (fflush(stdout) != 0) return 2;
    fprintf(stderr, "{\"n\":%d,\"alphabet\":\"", n);
    json_alpha();
    fprintf(stderr, "\",\"length\":%llu,\"trailer\":\"", (unsigned long long)length);
    for (int i = 0; i < 32; i++) fprintf(stderr, "%02x", digest[i]);
    fprintf(stderr, "\",\"tokens\":%llu,\"starts\":%llu,\"literal_bytes\":%llu}\n", (unsigned long long)tokens,
            (unsigned long long)starts, (unsigned long long)literal_bytes);
    return 0;
}
