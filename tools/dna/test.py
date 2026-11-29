"""test.py - golden test of tools/dna: the JSON of dna.py scan must be the JSON of the bot for the same word.

For W-0062, W-0205 and W-0206 (golden/*.detour) the bytes of `dna.py scan`, with the two timings set to 0
(golden/normalise.py), must have the size and SHA-256 of golden/expected.tsv, which golden/make_reference.py made with
the bot's own code. Then, when Pillow is the version of golden/pictures.tsv, `dna.py render` must draw the three
pictures with the SHA-256 values of that file (other versions: skipped, the pictures depend on Pillow's drawing).

    python3 -I tools/dna/test.py            (after  python3 tools/dna/dna.py build)
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
GOLD = os.path.join(HERE, "golden")
sys.path.insert(0, GOLD)
from normalise import normalise  # noqa: E402


def table(name):
    rows = [l.rstrip("\n").split("\t") for l in open(os.path.join(GOLD, name), encoding="utf-8")]
    return [r for r in rows if r and not r[0].startswith("#")][1:]


def run(*args):
    subprocess.run([sys.executable, "-I", os.path.join(HERE, "dna.py")] + list(args), check=True,
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def main():
    failed = 0
    for line in open(os.path.join(HERE, "SOURCES.txt"), encoding="utf-8"):      # the copies are still the bot's files
        parts = line.split()
        if len(parts) == 3 and len(parts[0]) == 64:
            with open(os.path.join(HERE, parts[1]), "rb") as f:
                same = hashlib.sha256(f.read()).hexdigest() == parts[0]
            failed += not same
            if not same:
                print("FAIL  %s is not the copy listed in SOURCES.txt" % parts[1])
    print("ok    the copied files have the hashes of SOURCES.txt" if not failed else "FAIL  SOURCES.txt")
    work = tempfile.mkdtemp(prefix="dnatest-")
    rows = table("expected.tsv")
    for wid, name, size, sha in rows:
        out = os.path.join(work, name)
        run("scan", os.path.join(GOLD, wid + ".detour"), "-o", out)
        with open(out, "rb") as f:
            data = normalise(f.read())
        ok = len(data) == int(size) and hashlib.sha256(data).hexdigest() == sha
        failed += not ok
        if ok:
            print("ok    %s: %d bytes, the JSON of the bot" % (wid, len(data)))
        else:
            print("FAIL  %s: %d bytes, sha256 %s (expected %s bytes, %s)" % (
                wid, len(data), hashlib.sha256(data).hexdigest(), size, sha))
        d = json.loads(open(out, encoding="utf-8").read())
        if sorted(d["fields"]) != sorted(k for k in d if k not in ("fields", "source")):
            failed += 1
            print("FAIL  %s: \"fields\" does not describe every key" % wid)
    pic_rows = table("pictures.tsv")
    want = open(os.path.join(GOLD, "pictures.tsv"), encoding="utf-8").readline().split()[-1]
    try:
        import PIL
    except ImportError:
        print("skip  pictures: Pillow is not installed")
        return failed
    if PIL.__version__ != want:
        print("skip  pictures: Pillow %s here, the reference pictures are drawn by Pillow %s" % (PIL.__version__, want))
        return failed
    for wid, name, sha in pic_rows:
        pdir = os.path.join(work, wid)
        if not os.path.isdir(pdir):
            run("render", os.path.join(work, wid + ".dna.json"), pdir)
        with open(os.path.join(pdir, name), "rb") as f:
            got = hashlib.sha256(f.read()).hexdigest()
        failed += got != sha
        print("%s  %s %s" % ("ok  " if got == sha else "FAIL", wid, name))
    return failed


if __name__ == "__main__":
    bad = main()
    print("ALL PASSED" if not bad else "%d FAILED" % bad)
    sys.exit(1 if bad else 0)
