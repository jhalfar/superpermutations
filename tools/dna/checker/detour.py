"""detour.py - words in the Detour format of the Superpermutation Almanac (.detour; https://superpermutations.com/format.txt).

A .detour file is one xz stream that holds a token stream: the header ("Detour", version 1, n, the alphabet), the tokens
and a trailer, the SHA-256 of the word. Python decompresses the xz stream (liblzma, with a memory limit that refuses an
LZMA2 dictionary above 64 MiB, as the Almanac's own tool does) and refuses anything after it; the tokens are decoded by
the C program gens/detour.c, a port of the decoder of the Almanac's Rust tool (Jay Pantone, MIT License; NOTICE), which
writes the letters to stdout. The file states no length; the trailer's SHA-256 must equal the SHA-256 of the letters
that the checker read. A Detour file is data: nothing in it is run.

    python -I checker/detour.py FILE.detour        print the header as JSON
"""
import json
import lzma
import os
import subprocess
import sys
import tempfile
import threading

import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # python -I drops the script folder
import limits
import registry

EXTS = (".detour",)
XZ_MAGIC = b"\xfd7zXZ\x00"
MAGIC = b"Detour"
MAX_N = 16
DICT_LIMIT = 64 << 20
MEMLIMIT = DICT_LIMIT + (4 << 20)    # liblzma's decoder needs the dictionary plus a little; a larger one is refused
CHUNK = 1 << 20


class DetourError(ValueError):
    """the file is not a Detour file this bot accepts."""


def is_detour(path):
    return os.path.basename(path).lower().endswith(EXTS)


def _refusal(e):
    s = str(e)
    if "Memory usage limit" in s or "memlimit" in s.lower():
        return "the file's xz dictionary is larger than 64 MiB"
    return "the file is cut off or damaged (xz: %s)" % (s or type(e).__name__)


class Reader:
    """the decompressed token stream of a .detour file, read(n) -> bytes ('' at the end). Raises DetourError for a file
    that is not one xz stream (a second stream or other bytes after it are refused, a cut-off file too)."""

    def __init__(self, path):
        self.f = open(path, "rb")
        head = self.f.read(len(XZ_MAGIC))
        if head != XZ_MAGIC:
            self.f.close()
            raise DetourError("not an xz stream: a .detour file is an xz stream holding the token stream")
        self.d = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=MEMLIMIT)
        self.pending = head
        self.done = False

    def read(self, n=CHUNK):
        while not self.done:
            if self.d.eof:
                if self.d.unused_data or self.f.read(1):
                    raise DetourError("data follows the end of the xz stream")
                self.done = True
                break
            if self.d.needs_input:
                b = self.pending or self.f.read(CHUNK)
                self.pending = b""
                if not b:
                    raise DetourError("the file is cut off or damaged (xz: the stream ends early)")
            else:
                b = b""
            try:
                out = self.d.decompress(b, max_length=n)
            except lzma.LZMAError as e:
                raise DetourError(_refusal(e))
            if out:
                return out
        return b""

    def close(self):
        self.f.close()


def header(path):
    """-> dict(n, alphabet, version); DetourError if the header is not valid. The alphabet must be n printable ASCII
    characters (the checkers take it as an argument)."""
    r = Reader(path)
    try:
        h = b""
        while len(h) < 8 + MAX_N:
            b = r.read(8 + MAX_N - len(h))
            if not b:
                break
            h += b
    finally:
        r.close()
    if h[:6] != MAGIC:
        raise DetourError("not a Detour file (it does not start with the bytes Detour)")
    if len(h) < 8:
        raise DetourError("bad header: the stream ends in the header")
    ver, n = h[6], h[7]
    if ver != 1:
        raise DetourError("bad header: the version byte is %d, not 1" % ver)
    if not 2 <= n <= MAX_N:
        raise DetourError("bad header: n must be from 2 to %d, not %d" % (MAX_N, n))
    alpha = h[8:8 + n]
    if len(alpha) < n:
        raise DetourError("bad header: the stream ends in the header")
    if any(alpha[i] >= alpha[i + 1] for i in range(n - 1)):
        raise DetourError("bad header: the alphabet bytes are not strictly increasing")
    if any(not 0x21 <= b <= 0x7E for b in alpha):
        raise DetourError("the alphabet has bytes that are not printable ASCII")
    return {"n": n, "alphabet": alpha.decode("ascii"), "version": ver}


class Stream:
    """the decoder process; read(n) gives letters. close() -> (exit code, last stderr line, summary dict or None)."""

    def __init__(self, path, limit=None, mem_gb=None):
        argv = [registry.binary("detour")] + (["--limit", str(int(limit))] if limit is not None else [])
        self.err = tempfile.TemporaryFile()
        self.src = Reader(path)
        self.proc = limits.popen(argv, mem_gb=mem_gb, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=self.err)
        self.feed_error = None
        self.feeder = threading.Thread(target=self._feed, daemon=True)
        self.feeder.start()

    def _feed(self):
        try:
            while True:
                b = self.src.read(CHUNK)
                if not b:
                    break
                self.proc.stdin.write(b)
        except (BrokenPipeError, OSError, ValueError) as e:
            if isinstance(e, DetourError):
                self.feed_error = str(e)
            # else the decoder stopped (an error, --limit, or a kill): its exit code tells
        finally:
            try:
                self.proc.stdin.close()
            except OSError:
                pass
            self.src.close()

    def read(self, n=-1):
        return self.proc.stdout.read(n)

    def close(self, kill=False):
        if kill and self.proc.poll() is None:
            self.proc.kill()
        self.proc.stdout.close()
        rc = self.proc.wait()
        self.feeder.join(timeout=30)
        self.err.seek(0)
        msg = self.err.read().decode(errors="replace").strip()
        self.err.close()
        summary = None
        lines = msg.splitlines()
        if lines and lines[-1].startswith("{"):
            try:
                summary = json.loads(lines[-1])
            except ValueError:
                summary = None
        last = lines[-1] if lines else ""
        if self.feed_error:
            last, summary = self.feed_error, None
        return rc, ("" if summary is not None else last), summary


def main(argv):
    if not argv:
        sys.exit(__doc__)
    try:
        print(json.dumps(header(argv[0])))
    except DetourError as e:
        sys.exit("refused: %s" % e)


if __name__ == "__main__":
    main(sys.argv[1:])
