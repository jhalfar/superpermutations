"""make_reference.py - the reference JSON and pictures of the three words in this folder, made with the bot's own code.

Run it inside a checkout of jhalfar/superpermutations-bot (the release this folder's SOURCES.txt names), with its
programs built into SUPERPERM_BIN:

    python -I checker/build.py
    python -I OUT/make_reference.py BOT_ROOT OUT

It follows the path of a public word through the bot: bot/canon.py (hashes, length), dna.compute (scan, summary, weave
windows), dna.split_windows / dna.weave_panels, dnajson.build (the file of the JSON button) and bot/dnarender.py (the
pictures of the DNA card). OUT gets W-nnnn.dna.json (with the timings of this run), expected.tsv (size and SHA-256 of
each JSON with its two timings set to 0, normalise.py) and pictures.tsv (SHA-256 of the three pictures, with the
Pillow version that drew them).
"""
import hashlib
import json
import os
import shutil
import sys
import tempfile
import zlib

root, out = os.path.abspath(sys.argv[1]), os.path.abspath(sys.argv[2])
sys.path.insert(0, os.path.join(root, "checker"))
sys.path.insert(0, os.path.join(root, "bot"))
sys.path.insert(0, out)

import canon         # noqa: E402
import dna           # noqa: E402
import dnajson       # noqa: E402
import dnarender     # noqa: E402
from normalise import normalise  # noqa: E402

WORDS = ["W-0062", "W-0205", "W-0206"]
rows, pics = [], []
for wid in WORDS:
    path = os.path.join(out, wid + ".detour")
    c = canon.canon_hash(path)
    meta = dict(c, wid=wid)
    work = tempfile.mkdtemp(prefix="ref-")
    try:
        S = dna.compute(path, meta, work, 13, rings=False)
        S = json.loads(json.dumps(S))                            # as the store keeps it
        with open(os.path.join(work, "letters.z"), "rb") as f:
            letters = zlib.decompress(f.read())
        with open(os.path.join(work, "windows.z"), "rb") as f:
            wins = dna.split_windows(S, zlib.decompress(f.read()))
    finally:
        shutil.rmtree(work, ignore_errors=True)
    panels = dna.weave_panels(S, letters, wins)
    name, data = dnajson.build(S, S["sha256_canon"], wid, None, dnajson.weave_of(panels))
    with open(os.path.join(out, name), "wb") as f:
        f.write(data)
    norm = normalise(data)
    rows.append((wid, name, len(norm), hashlib.sha256(norm).hexdigest()))
    for pic, png in (("strip", dnarender.strip_png(S)), ("waste", dnarender.waste_png(S)),
                     ("weave", dnarender.weave_png(S, panels, None))):
        pics.append((wid, pic + ".png", hashlib.sha256(png).hexdigest()))
with open(os.path.join(out, "expected.tsv"), "w", encoding="utf-8", newline="\n") as f:
    f.write("id\tfile\tbytes\tsha256\n")
    for r in rows:
        f.write("%s\t%s\t%d\t%s\n" % r)
import PIL  # noqa: E402
with open(os.path.join(out, "pictures.tsv"), "w", encoding="utf-8", newline="\n") as f:
    f.write("# Pillow %s\nid\tfile\tsha256\n" % PIL.__version__)
    for r in pics:
        f.write("%s\t%s\t%s\n" % r)
print("done")
