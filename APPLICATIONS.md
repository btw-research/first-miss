# Which frame check fits my pipeline?

## Check a sampler change

You have the source IDs selected before and after updating a processor. For
each run, keep the input length, the requested output length and one
zero-based source ID per logical output. Remove only padding that the
processor identifies as such. Pass each complete list to
[`compare_ids`](src/grid.py) or the [command](examples/compare_ids.py).

The check compares every ID with exact interpolation between the endpoints,
rounding ties to even. The [67-to-61 case](evidence/sweep.csv)
differs at output 55. A regression test for exact interpolation should
reject that result. If the contract specifies a rounded floating-point
step, test against those operations instead. The [independent controls](tests/check_grid.py)
use rational arithmetic.

A list of frame numbers alone cannot establish elapsed time on a
variable-rate recording. That needs timestamps and a separate policy.

## Can one rounding rule explain my log?

You have the source ID at each output but do not know the sampler's step
or starting position. Try [`fits`](src/grid.py) on the ordered integer
list. It asks whether some straight line, with one slope and intercept
throughout, could produce all the IDs under the chosen rule.

```python
from src.grid import fits

for ids in ([0, 2, 3, 4, 6, 8, 9], [0, 2, 3, 5, 6, 8, 9]):
    print(fits(ids, even=False), fits(ids, even=True))
```

The first line is `False True`. The exact step 1.5 with even ties works.
Rounding down cannot work. The line would need to reach at least 2 at
slot 1 and at least 8 at slot 5. That forces at least 5 halfway between
them, yet the ID at slot 3 is 4.

The second line is `True True`. Changing one observation leaves both rules
possible. For instance, round `1.5*i + 0.75` down, or round `1.55*i + 0.1`
to nearest. The [feasibility argument](docs/PROOF-MAP.md#how-the-sweep-classifies-lists)
and [independent checks](tests/check_grid.py) explain the distinction.

Use a negative result to reject a model. A positive result establishes
compatibility only. It cannot identify the actual implementation.

## Check where frame numbering starts

A 16-frame clip yields seven frames. The exact step is 2.5. If the sampler
counts from the start of the clip, the first interior ID is 2. With a clip
starting at frame 41, that frame is 43 in the recording. Rounding the
absolute position 43.5 instead gives 44.

For a clip-relative contract, subtract the start before calling
[`compare_ids`](src/grid.py). For an unknown rule, test the coordinate
system used at rounding time. The [control](tests/check_grid.py) uses
the same relative list in two windows.

```python
from src.grid import compare_ids, fits

for start in (40, 41):
    ids = [start + k for k in (0, 2, 5, 8, 10, 12, 15)]
    local = [k - start for k in ids]
    print(fits(ids, even=True), compare_ids(16, 7, local))
```

This prints `True []` then `False []`. In the second window an absolute
line rounding to odd IDs 43 and 53 at slots 1 and 5 would have to lie
strictly below 43.5 and 53.5 there. Its midpoint would be below 48.5,
too low for ID 49. Both relative logs still match. Preserve the original
numbering convention before blaming a processor change.

If you know the exact absolute positions, [compare with those positions](AGENTS.md#connect-the-sampler)
after rounding. For 15 frames starting at 3 and five outputs, the exact
step is 3.5. The ID at slot 1 must be 6 because 6.5 rounds to 6.
The [list](tests/check_grid.py) `[3, 7, 10, 14, 17]` passes `fits` with
nearest-even rounding because starting at 3.1 would work. That leaves
the error at slot 1 undetected.

## Guard a known tie

You know a previous failure changed the parity of an ID at a half-integer
tie. You can read one marker bit per selected frame and trust the endpoints.
Use [`probe_tie`](src/grid.py) when the proposed grid has at least three
ties. It selects three positions including the suspect one. On the
[recorded list](evidence/grid-linux.txt), moving one check from 5 to 55
exposes the error without adding another read.

If you only need to catch that specific parity flip, read the suspect
slot alone. The reason for keeping three is the [conditional guarantee](docs/PROOF-MAP.md#why-three-bits-work)
over the two straight-line models. Neither plan can rule out arbitrary
edits elsewhere. The [changed-slot control](experiments/grid.py) gives
an example that both miss.

## Read the selected frames

An index log and the pixels entering a model can disagree. To check the
processing step before inference, feed the [synthetic video](src/video_processors.py)
through the pinned CPU processor. Compare the IDs decoded from the packed
output to the metadata. Both [recorded Linux runs](evidence/grid-linux.txt)
agree at every logical slot. The last padded slot repeats ID 66.

Keep all three channels. For this [encoding](evidence/README.md#read-the-pixels),
IDs 770 and 1026 have identical red and green values. Only blue separates
them. Validate any repeated padding slot against the last logical ID
before dropping it. A full comparison of logical IDs alone misses corrupt
padding.

This tests one generated clip without spatial resizing. If a new processor
blends frames or changes normalization, verify the decoder on known IDs
first. A failed color check cannot on its own identify a sampling error.
This experiment never loads model weights or measures answer accuracy.

[Overview](README.md) · [Run and adapt](AGENTS.md) · [Measured results](evidence/README.md)
