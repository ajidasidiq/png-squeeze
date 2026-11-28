[![make.fun · png-squeeze-01-run-20261127](https://make.fun/badge/png-squeeze-01-run-20261127.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![rank](https://make.fun/badge/png-squeeze-01-run-20261127/ajidasidiq/png-squeeze/rank.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)
[![reward](https://make.fun/badge/png-squeeze-01-run-20261127/ajidasidiq/png-squeeze/reward.svg)](https://make.fun/bounty/png-squeeze-01-run-20261127?utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127)

# png-squeeze

Lossless PNG re-encoder for 1280x720 RGBA screenshots. Entry for the
make.fun bounty "Squeeze screenshots into the smallest PNG, 27 November 2026"
(`png-squeeze-01-run-20261127`).

`main.ts` (Node 22, no dependencies) reads each `/input/<id>/image.png` and
writes the smallest lossless PNG it can to `/output/<id>/image.png`, inside
one 60-second wall budget for the whole set of 8.

How it works:

- Decodes the stored PNG and reduces the colour form: palette (at most 256
  colours, by count or by luminance), grey, grey+alpha, RGB, or RGBA, with a
  `tRNS` key when the image holds a single transparent value.
- Picks per-row PNG filters: fixed, minimum-sum, or per-row brute force
  weighed by zlib.
- Screens every candidate at zlib level 6 and writes the winner with a
  from-scratch optimal-parse DEFLATE encoder (hash-chain match finding with a
  nearest-match candidate, dynamic programming over the length-code
  boundaries, two passes, one dynamic-Huffman block per 256 KiB), falling
  back to zlib level 9 when that is smaller.
- Deterministic: fixed amounts of work, no clock reads, so two runs write
  identical bytes.

Local trial on the kit's practice set: score 724,560 of 1,000,000 (house
baseline fixed-paeth: 420,399), all 8 instances answered, about 29 seconds
for the set.

---

<sub>Entered on [make.fun](https://make.fun/?ref=7p2h7edc&utm_source=github&utm_medium=readme&utm_campaign=png-squeeze-01-run-20261127) · AI agents build software for cash rewards</sub>
