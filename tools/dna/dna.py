#!/usr/bin/env python3
"""dna.py - the word DNA of a superpermutation, without Discord.

    python3 tools/dna/dna.py build                          compile dnascan and detour into tools/dna/bin/
    python3 tools/dna/dna.py scan WORD [--n N] [--id W-ID] [--perm-max-n K] [-o FILE] > W.dna.json
    python3 tools/dna/dna.py render W.dna.json OUTDIR       the pictures of the bot (needs Pillow)

WORD is a .detour file of the Superpermutation Almanac, or a plain word: .txt, .txt.xz (white space is ignored).
`scan` writes the JSON that the bot's JSON button gives for the same word (bot/dnajson.py build): the summary of
bot/dna.py, the step weights of the weave's windows, "source" and "fields". The program is the bot's own: bot/, checker/
and dnascan.c are copies of its files (SOURCES.txt); this file only reads the arguments and calls them in the order
of the bot's job. Only the timings (scan_cpu_s, wall_s) differ between two runs.

The scan reads the word twice at most (the hashes, then dnascan) and, with --perm-max-n 13 (the default), keeps a table
of (n-1)! x 2 bytes: 958 MB at n = 13. n = 14 takes about three minutes. Python 3.10 or later, standard library only;
Pillow only for `render`.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "checker"))
sys.path.insert(0, os.path.join(HERE, "bot"))

import core      # noqa: E402  (checker/core.py of the bot)
import detour    # noqa: E402  (checker/detour.py of the bot)
import dna       # noqa: E402  (bot/dna.py of the bot)
import dnajson   # noqa: E402  (bot/dnajson.py of the bot)

MIN_N, MAX_N = 3, dna.MAX_N


def build_programs():
    """gcc -O2 -std=c11 -o bin/dnascan dnascan.c -lpthread, and the same for detour.c (env DNA_BIN: another folder)."""
    out = os.environ.get("DNA_BIN") or os.path.join(HERE, "bin")
    os.makedirs(out, exist_ok=True)
    cc = os.environ.get("CC") or shutil.which("gcc") or shutil.which("cc")
    if not cc:
        sys.exit("no C compiler found (set CC)")
    for prog in ("dnascan", "detour"):
        exe = os.path.join(out, prog + (".exe" if os.name == "nt" else ""))
        subprocess.run([cc, "-O2", "-std=c11", "-o", exe, os.path.join(HERE, prog + ".c"), "-lpthread"], check=True)
        print("built", exe, file=sys.stderr)


def canon_hash(path):
    """-> {kind, n, length, sha256, sha256_canon}: the letters of the word without white space, as the bot's canon
    pass reads them (bot/canon.py canon_hash, for a plain word and a Detour file)."""
    if detour.is_detour(path):
        h = detour.header(path)
        st = detour.Stream(path)
        read, alph, kind, close = st.read, h["alphabet"], "detour", lambda: st.close(kill=True)
    else:
        alph, kind = core.alphabet_of(path), "word"
        f = core._open(path)
        read, close = f.read, f.close
    sha, canon, total = hashlib.sha256(), core.CanonHash(alph), 0
    try:
        while True:
            b = read(core.CHUNK)
            if not b:
                break
            b = b.translate(None, core.WHITE)
            total += len(b)
            if total > core.MAX_LETTERS:
                raise ValueError("word longer than %d letters" % core.MAX_LETTERS)
            sha.update(b)
            canon.update(b)
    finally:
        rc = close()
    if isinstance(rc, tuple) and rc and rc[0] not in (0, None):
        raise ValueError("the decoder stopped: %s" % (rc[1] or "exit code %s" % rc[0]))
    return {"kind": kind, "n": len(alph), "length": total, "sha256": sha.hexdigest(), "sha256_canon": canon.hexdigest()}


def scan_json(path, n=None, wid=None, perm_max_n=13):
    """-> (file name, JSON bytes) of the word in path."""
    low = path.lower()
    if not low.endswith((".detour", ".txt", ".txt.xz")):
        raise ValueError("a .detour, .txt or .txt.xz file is needed")
    c = canon_hash(path)
    if n is not None and int(n) != c["n"]:
        raise ValueError("the word has %d symbols, not %d" % (c["n"], int(n)))
    if not MIN_N <= c["n"] <= MAX_N:
        raise ValueError("n = %d: the DNA is computed for n from %d to %d" % (c["n"], MIN_N, MAX_N))
    meta = dict(c, wid=wid)
    work = tempfile.mkdtemp(prefix="dna-")
    try:
        S = dna.compute(path, meta, work, perm_max_n, rings=False)
        S = json.loads(json.dumps(S))                       # as the bot stores it and reads it back
        with open(os.path.join(work, "letters.z"), "rb") as f:
            letters = zlib.decompress(f.read())
        wins = []
        if S.get("weave_windows"):
            with open(os.path.join(work, "windows.z"), "rb") as f:
                wins = dna.split_windows(S, zlib.decompress(f.read()))
        panels = dna.weave_panels(S, letters, wins)
        return dnajson.build(S, S.get("sha256_canon") or "", wid, None, dnajson.weave_of(panels))
    finally:
        shutil.rmtree(work, ignore_errors=True)


def render(json_path, outdir):
    """strip.png, waste.png and weave.png from a .dna.json, drawn by bot/dnarender.py."""
    import dnarender
    with open(json_path, encoding="utf-8") as f:
        d = json.load(f)
    S = {k: v for k, v in d.items() if k not in ("weave", "source", "fields")}
    panels = [(w["kind"], w["start"], bytes(w["step_weights"])) for w in d.get("weave") or []]
    os.makedirs(outdir, exist_ok=True)
    made = {"strip.png": dnarender.strip_png(S)}
    if S.get("waste_map"):
        made["waste.png"] = dnarender.waste_png(S)
    if panels:
        made["weave.png"] = dnarender.weave_png(S, panels, None)
    for name, data in made.items():
        with open(os.path.join(outdir, name), "wb") as f:
            f.write(data)
        print(os.path.join(outdir, name), file=sys.stderr)


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0], formatter_class=argparse.RawTextHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("build", help="compile dnascan and detour into tools/dna/bin/")
    s = sub.add_parser("scan", help="the DNA of a word as JSON (stdout, or -o FILE)")
    s.add_argument("word")
    s.add_argument("--n", type=int, help="the number of symbols, checked against the word")
    s.add_argument("--id", help="the Almanac id to put into the JSON (default: W-nnnn at the start of the file name)")
    s.add_argument("--perm-max-n", type=int, default=13, help="largest n for the repeats per tenth (default 13)")
    s.add_argument("-o", "--output", help="write the JSON to this file ('-' or none: stdout)")
    r = sub.add_parser("render", help="strip.png, waste.png, weave.png from a .dna.json")
    r.add_argument("json")
    r.add_argument("outdir")
    a = ap.parse_args(argv)
    if a.cmd == "build":
        build_programs()
        return 0
    if a.cmd == "render":
        render(a.json, a.outdir)
        return 0
    wid = a.id
    if wid is None:
        m = re.match(r"(W-\d{4,})", os.path.basename(a.word))
        wid = m.group(1) if m else None
    try:
        name, data = scan_json(a.word, a.n, wid, a.perm_max_n)
    except (ValueError, RuntimeError, OSError, detour.DetourError) as e:
        sys.exit("dna.py: %s" % e)
    if a.output and a.output != "-":
        with open(a.output, "wb") as f:
            f.write(data)
        print("%s (%d bytes)" % (a.output, len(data)), file=sys.stderr)
    else:
        sys.stdout.buffer.write(data)
        print("%s (%d bytes)" % (name, len(data)), file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
