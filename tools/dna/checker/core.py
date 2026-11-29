"""core.py - shared part of the superpermutation bots (GitHub Action and Discord): check one word.

A word is checked by streaming it (plain text or .xz, or the output of a recipe decoder) through the C checker
`verify_stream` / `vfast` (gens/verify_stream.c, gens/vfast.c), while its SHA-256 is computed on the fly. The symbols of a plain word
are found from the word itself (they must be n distinct characters); white space anywhere is ignored. Nothing is written
to disk.

    python -I checker/core.py check WORD [VERIFY_STREAM_EXE] [THREADS]      -> one JSON line
"""
import hashlib
import json
import lzma
import os
import subprocess
import sys
import time

import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))  # python -I drops the script folder
import engine
import limits
import registry

CHUNK = 1 << 22
WHITE = b" \t\r\n\x0b\x0c"       # dropped anywhere in a word, so wrapped lines are fine
MAX_LETTERS = 200_000_000_000    # cap on a plain word (n = 14 words have 9.4e10); stops decompression bombs


def _open(path):
    if path.endswith(".xz"):
        return lzma.open(path, "rb")
    return open(path, "rb")


def alphabet_of(path, sample=1 << 24):
    """the distinct symbols of the word, sorted by byte value (from the first `sample` bytes; a symbol that appears
    later is counted by the checker as a foreign byte). The order only numbers the symbols for the checker: the
    SHA-256 is of the letters as they are, so it does not depend on it."""
    with _open(path) as f:
        data = f.read(sample)
    return bytes(sorted(set(data) - set(WHITE))).decode("latin-1")


CANON_SYMBOLS = b"0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZ"
NOT_PRINTABLE = "the alphabet has bytes that are not printable ASCII"      # detour.header's text


def printable(alph):
    """v2.1: every symbol is printable ASCII ! .. ~ (the Superpermutation Almanac's rule, which the Detour
    header already follows); a word in other bytes is refused by both checkers."""
    b = alph.encode("latin-1") if isinstance(alph, str) else bytes(alph)
    return all(0x21 <= c <= 0x7E for c in b)


class CanonHash:
    """SHA-256 of the word relabelled so that its letters, in the order of their first appearance, become 0, 1, ..., 9,
    A, B, ... (the convention of the Superpermutation Almanac: two relabellings of one word get the same value).
    update() takes the letters without white space; bytes outside the alphabet are hashed as they are (such a word is
    not valid anyway). Until every letter of the alphabet has appeared the bytes are kept. v2.1: the rule is
    by byte offset, so it does not depend on the sizes of the chunks given to update() (the engine's sp check bot has
    the same rule): no value (hexdigest() returns None) when the last letter of the alphabet first appears at offset
    `hold` (64 MiB) of the letters or later; a word that ends before that offset with letters missing is relabelled by
    the letters it has."""

    def __init__(self, alph, hold=1 << 26):
        self.alph = set(alph.encode("latin-1") if isinstance(alph, str) else alph)
        self.order, self.pending, self.held, self.hold = [], [], 0, hold
        self.table, self.h, self.failed = None, hashlib.sha256(), False

    def _build(self):
        t = bytearray(range(256))
        for i, c in enumerate(self.order):
            t[c] = CANON_SYMBOLS[i]
        self.table = bytes(t)
        for b in self.pending:
            self.h.update(b.translate(self.table))
        self.pending = []

    def update(self, b):
        if self.failed or not b:
            return
        if self.table is not None:
            self.h.update(b.translate(self.table))
            return
        new = (set(b) & self.alph) - set(self.order)
        if new:
            self.order += sorted(new, key=b.index)
        if len(self.order) == len(self.alph):                 # complete in this chunk: where did the last letter come?
            if self.held + max(b.index(c) for c in new) >= self.hold:
                self.failed, self.pending = True, []
                return
            self.pending.append(bytes(b))
            self.held += len(b)
            self._build()
            return
        self.held += len(b)
        if self.held >= self.hold:                            # the first `hold` bytes lack a letter
            self.failed, self.pending = True, []
            return
        self.pending.append(bytes(b))

    def hexdigest(self):
        if self.failed or len(self.alph) > len(CANON_SYMBOLS):
            return None
        if self.table is None:
            self._build()
        return self.h.hexdigest()


def check_stream(read, alph, exe=None, threads=2, mem_gb=None, max_letters=MAX_LETTERS, shard=None, progress=None,
                 path=None):
    """feed read(CHUNK) -> bytes into the checker for the alphabet alph; returns the checker's JSON dict plus
    sha256 (of the letters; white space anywhere is dropped before the checker and the hash), letters_read (bytes read),
    checker_rc.
    shard=(i, k): the checker tracks only the permutations of rank range i of k (its `missing` is for that range).
    progress(total_bytes_read) is called once per chunk (not per byte); it must be quick."""
    n = len(alph)
    if not 2 <= n <= registry.MAX_N:
        return {"valid": False, "error": "n = %d is outside 2..%d" % (n, registry.MAX_N)}
    if n > registry.MAX_N_EXACT and shard is None:      # the bit table of n = 15 has 163 GB: only in shards
        return {"valid": False, "error": "n = %d needs the bit table in shards (n!/8 bytes in one pass)" % n}
    if not printable(alph):          # v2.1: the Almanac's rule, for the C checkers and the engine alike
        return {"valid": False, "error": NOT_PRINTABLE}
    if not exe and n <= engine.MAX_N and engine.enabled():     # v2.1: the engine (checker/engine.py)
        return engine.stream(read, alph, threads, mem_gb, max_letters, shard, progress, path=path)
    if read is None:
        raise ValueError("check_stream needs a reader without the engine")
    if exe:
        cmd = [exe, str(n), alph, str(threads)]
    else:
        prog, extra = registry.pick_checker(n)
        cmd = [registry.binary(prog), str(n), alph] + (extra if extra else [str(threads)])
    if shard is not None:
        cmd += ["--shard", "%d/%d" % (shard[0], shard[1])]
    proc = limits.popen(cmd, mem_gb=mem_gb, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    h = hashlib.sha256()
    canon = CanonHash(alph)
    total, too_long, read_error = 0, False, None
    try:
        while True:
            try:
                b = read(CHUNK)
            except OSError as e:        # v2.1: a read error is not the end of the word
                read_error = str(e) or type(e).__name__
                break
            if not b:
                break
            total += len(b)
            if progress is not None:
                progress(total)
            if total > max_letters:
                too_long = True
                break
            b = b.translate(None, WHITE)
            proc.stdin.write(b)
            h.update(b)
            canon.update(b)
    except (BrokenPipeError, OSError):
        pass    # the checker ended early; its output line below says why
    finally:
        try:
            proc.stdin.close()
        except OSError:
            pass
    out = proc.stdout.read().decode(errors="replace")
    proc.stdout.close()
    rc = proc.wait()
    lines = [x for x in out.strip().splitlines() if x.startswith("{")]
    if not lines:
        return {"valid": False, "error": "checker gave no result (rc %d, out of memory?)" % rc, "checker_rc": rc}
    res = json.loads(lines[-1])
    res.update({"alphabet": alph, "sha256": h.hexdigest(), "sha256_canon": canon.hexdigest(), "checker_rc": rc,
                "letters_read": total, "valid": rc == 0 and not too_long and read_error is None})
    if too_long:
        res["error"] = "word longer than %d letters" % max_letters
    if read_error is not None:
        res["error"] = "the file could not be read to its end: %s" % read_error
    return res


def check(path, exe=None, threads=2, mem_gb=None, shard=None, progress=None):
    """check the plain word at path (.txt or .xz); returns a dict with n, length, sha256, valid and the checker's counts."""
    alph = alphabet_of(path)
    t0 = time.time()
    if not 2 <= len(alph) <= registry.MAX_N:
        return {"file": os.path.basename(path), "valid": False, "error": "found %d symbols" % len(alph)}
    if exe and os.path.exists(exe):
        exe = os.path.abspath(exe)
    if not exe and not path.endswith(".xz") and len(alph) <= engine.MAX_N and engine.enabled():
        res = check_stream(None, alph, None, threads, mem_gb, shard=shard, progress=progress, path=path)  # v2.1: the
    else:                                                                       # engine reads the plain file itself
        with _open(path) as f:
            res = check_stream(f.read, alph, exe, threads, mem_gb, shard=shard, progress=progress)
    res.update({"file": os.path.basename(path), "kind": "word", "seconds": round(time.time() - t0, 1)})
    return res


def main(argv):
    if len(argv) >= 2 and argv[0] == "check":
        exe = argv[2] if len(argv) > 2 else None
        thr = int(argv[3]) if len(argv) > 3 else 2
        print(json.dumps(check(argv[1], exe, thr)))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv[1:])
