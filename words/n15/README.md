# A superpermutation on 15 symbols, 1,401,312,498,364 letters

`superpermutation-15-1401312498364.detour` holds a word of 1,401,312,498,364 letters on the alphabet
`0123456789ABCDE` that contains all 1,307,674,368,000 permutations of 15 symbols. It is a Detour file, the
Superpermutation Almanac's compact format: the site's `detour` tool decodes it to the letters.

SHA-256 of the word (the decoded letters, no line feed):
`667368a291ff2b832dd9fd0fce38a35cd718976dc589a1c69ec977e0e16e02ed`.
SHA-256 of the file: `0655d884c6783a3d000b41eea60b0c80c7d616c55232c1005168983c14b161df`.

The construction is Jay Pantone's n = 14 word W-0213: its selection (carrier A and the (7,4) blocks of Stefan
Djokovic, the (8,3) blocks of W-0211, whose note credits Gemini Neon's mixed-width lift) and its order of pieces.
I recovered that selection and order from the W-0213 word, lifted them to 15 symbols and chose the openings again.
The word is 12,913,025 letters shorter than Derek Mahoney's 1,401,325,411,389 (17 November 2026) and 12,917,272
shorter than my earlier recipe in `recipes/n15/`.

Checks: the Almanac's `detour` tool reads the file and gives the length and SHA-256 above; the decoded word passes
the group check of `recipes/n15/` (every permutation occurs); the Discord superpermutation checker confirmed it
(check #62, 30 November 2026).
