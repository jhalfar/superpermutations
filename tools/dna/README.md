# Word DNA

The DNA of a superpermutation is what one pass over its letters shows: how many steps between consecutive
permutations add one, two, three, four or more letters, how many permutations occur more than once, where the long
joins between the big building blocks are, and where the letters go (the ledger
$`L = F_3 + (n-3) + R + c_4 + T^* + J`$, with $`F_3 = n! + (n-1)! + (n-2)!`$). The numbers come in a summary of about
60 to 90 KB, with a strip along the word and a map of the waste by level. The JSON file adds the step weight of every
letter of a few windows (the weave), which makes it 1 to 3 MB for the test words. This folder computes it for a word of the
[Superpermutation Almanac](https://superpermutations.com) (a `.detour` file) or for a plain word (`.txt`, `.txt.xz`),
with the same programs as my Discord bot, so you do not need the bot to get the numbers.

The output is the file that the JSON button of the bot's DNA card gives. The bot is
[jhalfar/superpermutations-bot](https://github.com/jhalfar/superpermutations-bot); its page on the same data is
[docs/DNA.md](https://github.com/jhalfar/superpermutations-bot/blob/main/docs/DNA.md).

## Build

You need a C compiler and Python 3.10 or later. The summary needs only the standard library.

    python3 tools/dna/dna.py build          # tools/dna/bin/dnascan and tools/dna/bin/detour

This is `gcc -O2 -std=c11 -o dnascan tools/dna/dnascan.c -lpthread` and the same for `detour.c`, which decodes the
Detour format (it is only needed to hash a `.detour` file). `DNA_BIN` names another folder for the programs.

## Run

    python3 tools/dna/dna.py scan words/superpermutation-14-93904778043.detour > W-0108.dna.json
    python3 tools/dna/dna.py scan W-0206.detour --id W-0206 -o W-0206.dna.json
    python3 tools/dna/dna.py render W-0206.dna.json pictures/         # strip.png, waste.png, weave.png (Pillow)

* `scan WORD` takes a `.detour`, `.txt` or `.txt.xz` file with 3 to 14 symbols. White space in a plain word is
  ignored, and its symbols are the distinct characters of the file. `--n N` stops with an error if the word has another
  number of symbols. `--id W-0206` puts that Almanac id into the JSON; without it the id is taken from a file name that
  starts with `W-` and four or more digits, and is `null` otherwise. `--perm-max-n 13` (the default) is the largest n for
  which the repeated permutations per tenth of the word are counted; they need a table of $`(n-1)! \cdot 2`$ bytes, 958 MB
  at n = 13.
* The scan reads the word twice, once for its hashes and length and once for the numbers. The three test words
  (n = 9 and 10) take under a second each. The bot's own figure for an n = 14 Detour word is about three minutes on one
  thread and 0.1 GB, because the Detour stream is not decoded to letters for the numbers; I did not time n = 14 for
  this tool. The pictures take a few seconds.
* `render` draws the three pictures of the bot's DNA card that need only the JSON: the strip, the waste map and the
  weave. The circle picture of n up to 10 and the picture that compares a word with its parent need the per-step file or
  a second word, and are not drawn here. The bytes of a picture depend on the Pillow version; the pictures of `golden/` were drawn by
  Pillow 12.1.1.
* Two runs on the same word give the same bytes except for the two timings, `scan_cpu_s` and `wall_s`.

## The JSON

One object, keys sorted, no spaces, no newline at the end. Next to the summary it has `weave` (added when the file is made), `source` and
`fields`. `fields` gives one line for every key of the file, with its unit; the lines are these:

| key | what it is |
|---|---|
| `version` | version of the summary format |
| `n`, `length`, `kind` | symbols of the word, its length in letters, how it was read (`detour` or `word`) |
| `id`, `sha256_canon`, `sha256` | the Almanac id (or `null`), the SHA-256 of the word with its letters renamed in order of first appearance (the Almanac's hash), the SHA-256 of the letters as they are |
| `steps_by_weight` | steps between consecutive permutation windows by weight $`w`$ (letters added), $`w = 1 \dots n`$ |
| `hist5` | the same counts folded into weights 1, 2, 3, 4 and 5 or more |
| `windows`, `repeated`, `starts`, `literals` | permutation windows read, repeated permutations (windows minus $`n!`$, 0 for a word where every permutation occurs once), windows that start a fresh run, restarts after a gap of more than n letters |
| `joins` | steps of weight 5 or more: `count`, `letters`, `mean_weight`, `cost_J` (letters above a weight-3 step), `mean_cost` |
| `runs` | longest run of consecutive steps of weight at most 1, 2 and 3 (`w1`, `w2`, `w3`) |
| `ledger` | where the letters go: `F3`, `n_minus_3`, `R` (repeats), `c4` (weight-4 steps), `T_star` (trail-end term), `J` (join cost), and `check`, which is 0 when the terms add up to the length |
| `units` | the word cut at its joins: pieces, `rings` (pieces that are exactly a chain of whole closed trails, `null` below n = 11), `walk_units`, the 40 `biggest` and `pieces` as pairs [length, count] |
| `has_new`, `distinct`, `repeats_per_tenth` | whether first occurrences were tracked, the number of different permutations, repeated windows in each tenth of the word |
| `bins` | the strip: 3,200 equal stretches of the word with seven counts each (steps of weight 1, 2, 3, 4, 5 or more, letters added by joins, permutations seen for the first time) |
| `waste_map` | the level map: 800 columns, one row per level $`k = 1 \dots n-1`$, the extra letters per step of the level-k pieces |
| `weave_windows` | the windows kept for the weave: kind, start letter, letters kept |
| `weave` | the windows themselves: `kind`, `start`, `length` and `step_weights`, the weight of the step that added each letter (0 for a letter of no step); the first window holds the first 1,048,576 letters at most, the others at most 280,000 |
| `scan_cpu_s`, `wall_s` | seconds of CPU of the scan and of the whole job |
| `source` | what word the file is of: id, n, length, SHA-256, the bot version and where the full word is |

## What is copied

`dnascan.c`, `detour.c`, `bot/dna.py`, `bot/dnajson.py`, `bot/dnarender.py`, `bot/fonts/`, `checker/core.py` and
`checker/detour.py` are byte for byte the files of the bot at its release v2.0.0; `SOURCES.txt` lists their SHA-256
values. `dna.py` here is thin: it hashes the word as the bot's canon pass does, calls `bot/dna.py` in the order of
the bot's DNA job and writes what `bot/dnajson.py` builds. `bot/config.py` and the three small files of `checker/`
(`registry.py`, `limits.py`, `engine.py`) stand in for the parts of the bot that these files import and are not copies.
Because of `bot/config.py`, `source.bot_version` says `2.0.0`.

## Test

    bash tools/dna/test.sh

builds the programs and checks that `scan` gives, for W-0062 (n = 10), W-0205 and W-0206 (n = 9), the bytes of the bot
(the SHA-256 values are in `golden/expected.tsv`; the two timings are set to 0 on both sides, `golden/normalise.py`),
and that the three pictures of each have the hashes of `golden/pictures.tsv` when Pillow is that version. The reference
was made by `golden/make_reference.py`, which runs the bot's own code. It takes about five seconds.

## Credit

The three test words are words of the Almanac (CC BY 4.0): W-0062 is mine, W-0205 is Jaiden Shin's and W-0206 is Stefan Djokovic's.
`detour.c` is a port to C of the decoder of Jay Pantone's `detour` tool (MIT licence; see NOTICE). The Detour format is
described at https://superpermutations.com/format.txt. The pictures use the DejaVu Sans fonts (`bot/fonts/LICENSE_DEJAVU`).
