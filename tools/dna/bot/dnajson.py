"""dnajson.py - machine-readable DNA (v2.4): the stored summary of a public word as one JSON file, plus "source" (what
word it is) and "fields" (one plain line per top-level key: what it measures, its unit). Pure functions. The summary is
the one dna.py stores; a private check's DNA is never stored, so it can never be offered here.
"""
import json
import os as _os, sys as _sys
_sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))

import config

# one line per top-level key of a summary (dna.summarise and dna.compute); written from the code that fills it
FIELDS = {
    "version": "Version of the summary format (dna.DNA_VERSION); a number, no unit.",
    "n": "Number of symbols of the word (n); the word is a superpermutation candidate on n symbols.",
    "length": "Length of the word in letters.",
    "kind": "How the bot read the word: detour (Almanac token stream), word (plain letters), spra, recipe or uplan.",
    "id": "Almanac W-id of the word when it has one, else null.",
    "sha256_canon": "SHA-256 of the word as canonical text (lower-case hex); the key of this summary.",
    "sha256": "SHA-256 of the file the bot read (lower-case hex); null when not known.",
    "steps_by_weight": "Steps between consecutive permutation windows, counted by weight w = letters added (index 0 is "
                       "w = 1, up to w = n); a count of steps.",
    "hist5": "The same counts folded into five numbers: weights 1, 2, 3, 4 and 5 or more; a count of steps.",
    "windows": "Number of permutation windows read (every window that is a permutation, repeats included): steps plus starts.",
    "repeated": "Repeated permutations: windows minus n!; 0 means the word is Hamiltonian (every permutation exactly "
                "once); a count.",
    "starts": "Windows that begin a fresh run (the first window and every restart after a gap); a count.",
    "literals": "Restarts that came after a gap of more than n letters (letters written out); a count.",
    "joins": "Steps of weight 5 or more: count, letters added (letters), mean_weight (letters per join), cost_J (letters "
             "above a weight-3 step: sum of weight - 3) and mean_cost (cost_J per join).",
    "runs": "Longest run of consecutive steps of weight at most 1 (w1), 2 (w2) and 3 (w3); a count of steps.",
    "ledger": "Where the letters go: F3 = n! + (n-1)! + (n-2)!, n_minus_3, R (repeated windows), c4 (weight-4 steps), "
              "T_star (trail-end term), J (join cost) and check (length minus the sum of these; 0 when it balances); "
              "all in letters.",
    "units": "The word cut at joins into pieces: units (pieces), rings (pieces that are exactly a chain of whole trails; "
             "null for n < 11), walk_units (the others), biggest (the 40 longest pieces: start letter and span in "
             "letters), pieces (pairs [span in letters, how many pieces of that span]).",
    "has_new": "True when the scan also tracked first occurrences (then distinct, repeats_per_tenth and the new column of "
               "bins exist).",
    "scan_cpu_s": "CPU time of the scan; seconds.",
    "wall_s": "Wall-clock time of the whole job (scan, windows, picture); seconds.",
    "bins": "The strip: 3,200 equal stretches of the word (left to right); per stretch seven counts: steps of weight 1, "
            "2, 3, 4, 5 or more, letters added by joins, and permutations seen for the first time (zeros without "
            "has_new).",
    "waste_map": "The level map: cols (800) columns of equal letter width and levels, one row per level k = 1 .. n-1; "
                 "each cell is the extra letters per step of the level-k pieces there (steps of weight w <= k cost "
                 "w - 1), null where the level has no step.",
    "distinct": "Different permutations present in the word (n! when it is a superpermutation); a count.",
    "repeats_per_tenth": "Repeated windows in each tenth of the word, ten numbers from the start to the end; a count.",
    "weave_windows": "The windows kept for the weave picture: kind (busiest, seam, ...), start letter and letters kept.",
    "weave": "The weave's data (added when the file is made, not part of the stored summary): a list of windows, each "
             "{kind (start, busiest, seam, ...), start (0-based index of its first letter in the word), length "
             "(letters), step_weights (one integer per letter: the weight of the step that added that letter, 0 for a "
             "letter of no step; 1 .. n)}. The start window holds the first 1,048,576 letters at most; the others "
             "are windows of at most 280,000 letters.",
}
REPLY_MAX = 9 << 20       # one message takes 10 MiB without a boost (as dnapost.UPLOAD_MAX)
FIELD_FALLBACK = "Not documented in this version of the bot."


def fields_for(S, extra=()):
    """one line per top-level key of S (and of the extra keys added to the file), in key order."""
    return {k: FIELDS.get(k, FIELD_FALLBACK) for k in list(S) + [x for x in extra if x not in S]}


def weave_of(panels):
    """[(kind, start, bytes of step weights)] -> the "weave" list of the file (plain lists, nothing cut)."""
    return [{"kind": k, "start": int(a), "length": len(b), "step_weights": list(b)} for k, a, b in panels]


def source_of(S, key, wid=None, check_no=None):
    """what word the file is of: W-id (when it has one), the check number (when it is a public check), n, length, the
    SHA-256 and the bot's version."""
    src = {"id": wid or S.get("id"), "n": S["n"], "length": S["length"], "sha256": S.get("sha256_canon") or key,
           "bot_version": config.VERSION,
           "full_word": ("the full word is the Almanac's Detour file, https://superpermutations.com/w/%s" % wid
                         if wid else "the full word is the file that was checked; the bot does not keep it") +
                        "; the pictures' full-resolution data are not stored (this file has the summary and the weave "
                        "windows)"}
    if check_no:
        src["check"] = int(check_no)
    return src


def weave_from_store(cfg, key, S):
    """the weave of a stored word: its start (letters.z) and windows (windows.z); [] when the bot kept none."""
    import dna
    letters = dna.load_letters(cfg, key)
    return weave_of(dna.weave_panels(S, letters, dna.load_windows(cfg, key, S)))


def file_name(S, key, wid=None, check_no=None):
    """W-0223.dna.json, check-12.dna.json, or <first 12 hex of the SHA-256>.dna.json."""
    wid = wid or S.get("id")
    if wid:
        return "%s.dna.json" % wid
    if check_no:
        return "check-%d.dna.json" % int(check_no)
    return "%s.dna.json" % str(key or S.get("sha256_canon") or "word")[:12]


def build(S, key, wid=None, check_no=None, weave=None):
    """the summary plus "weave" (the step weights of the weave's windows, when given), "source" and "fields" -> (file
    name, JSON bytes). Same input, same bytes."""
    d = dict(S)
    if weave is not None:
        d["weave"] = weave
    d["source"] = source_of(S, key, wid, check_no)
    d["fields"] = fields_for(S, ["weave"] if weave is not None else ())
    data = json.dumps(d, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    return file_name(S, key, wid, check_no), data
