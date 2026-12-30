# First Miss

**Use this Python checker to find which frames a video sampler chose differently from exact, evenly spaced sampling.** Give it the source frame numbers in output order. It returns every mismatch, including the expected and actual frame.

## Why this exists

A team changing video processors needs to know whether its tests will catch a change in frame selection. Two processors can agree to round to the nearest even number at a tie and still select different frames. **One of them may never reach the tie.**

Across [8,256 small grids](evidence/sweep.csv), computing the step first changed the selected frames on **148 grids** compared with exact interpolation. The original spot checks accepted **8 of those 148**. Multiplying the integers before dividing matched the reference on every grid in this sweep. These are all pairs of lengths from 2 through 129 with no upsampling. They say nothing about how often those lengths occur in videos.

## What's inside

- The [comparison command](examples/compare_ids.py) and [integer reference](src/grid.py) check a complete list of IDs.
- A [synthetic video](src/video_processors.py) lets you read the chosen frame numbers from the pixels that reach the Qwen3-VL processor output. [Recorded runs](evidence/README.md) include two versions of Transformers.
- The [experiment](experiments/grid.py) and [independent controls](tests/check_grid.py) compare exact arithmetic, a rounded step and sparse checks.
- [Lean proofs](formal/Mapping/Grid.lean) show when three marker bits determine all 61 IDs and why the measured list falls outside those assumptions. The [proof map](docs/PROOF-MAP.md) separates the theorems from the measurements.

[Choose a check](APPLICATIONS.md) · [Use it in a pipeline](AGENTS.md)

## How a tie disappears

Select 61 frames from 67. Keep the first and last frames. Count from zero.
The source spans 66 intervals and the output spans 60. Each step advances
by 66/60 of a source interval. At output slot 55, two orders of operations
give different answers.

| Calculation | Position | Chosen frame |
|---|---:|---:|
| Evaluate the fraction 55 × 66 / 60 exactly | 60.5 | **60** |
| Store 66 / 60 in binary64, then multiply by 55 | 60.50000000000001 | **61** |

Binary64 stores the step 1.1 a little high. In the first row, frames 60 and 61 are equally close, so the even ID wins. In the second, frame 61 is closer. If your contract specifies those binary64 operations, 61 is the correct result. Agree on the reference before treating a difference as a bug.

## Compare all the IDs

Use Python 3.11+ with the standard library. Run from the repository root.
For a short example, take six input frames, request three outputs and supply
the returned IDs 0, 3 and 5.

```sh
python3 -BS examples/compare_ids.py 6 3 0 3 5
```

```text
Differences (slot, exact, actual) [(1, 2, 3)]
No three-probe plan. The proposal needs at least three half-integer ties.
```

The midpoint is 2.5. The sampler returned 3 where the exact rule selects 2. Change the middle ID to 2 and the difference list is empty. You can check the entire list even when there are too few ties to use the three-probe method.

A successful command means the checker could read your input. To gate a change, keep the requested output count fixed and require an empty list from [`compare_ids`](src/grid.py). When several slots differ, the command suggests a check for the first half-integer tie whose ID changed parity, if a plan exists. That plan can miss other changes.

To see the 67-frame case, run `python3 -BS experiments/grid.py`. The only discrepancy is `[(55, 60, 61)]`.

## Which check should I keep?

Use the [full comparison](APPLICATIONS.md#check-a-sampler-change) whenever you can read every source ID. If only a few marker bits are available, paint each frame with one bit, 0 for an even ID and 1 for an odd ID. Read that bit at selected output slots.

| Returned list | Bits at 5, 15, 25 | Bits at 15, 25, 55 | Full comparison |
|---|---|---|---|
| Exact interpolation | 000 | 000 | Matches |
| Rounded step | 000 | 001 | Differs at 55 |
| Exact list with frame 38 changed to 39 at slot 35 | 000 | 000 | Differs at 35 |

The original plan misses the rounded step. Once you know the suspect slot, [move one check to 55](APPLICATIONS.md#guard-a-known-tie). To catch just that off-by-one change, one bit there suffices. The third row is a deliberately planted change that both triples miss.

When the frame numbers are missing or untrusted, [check the pixels](APPLICATIONS.md#read-the-selected-frames). For the 67-frame example, the synthetic video encodes frames 60 and 61 as RGB `(0, 60, 0)` and `(255, 61, 0)`. On the tested [Linux runs](evidence/grid-linux.txt), both processor versions produced `(255, 61, 0)` at slot 55. The metadata also said 61.

If the sampler's rule is unknown, [test the log against both rounding rules](APPLICATIONS.md#can-one-rounding-rule-explain-my-log).
Some lists fit both. You can rule out an explanation without learning
which implementation produced the frames. For a [clip cut from a longer
recording](APPLICATIONS.md#check-where-frame-numbering-starts), first
establish where numbering starts. At a tie, shifting the origin by one
frame changes which neighbor is even.

## How often did the checks miss?

The [sweep](evidence/sweep.csv) compared every returned ID with the integer reference. The processor's index routine matched the rounded-step simulation on all 8,256 grids in both tested versions. Only the 67-to-61 case went through pixel preprocessing.

| Returned IDs | Grids | Original checks accepted |
|---|---:|---:|
| Equal to the reference | 8,108 | Skipped |
| Different, explainable by rounding a straight line down | 138 | 0 |
| Outside both rounding models below | 10 | 8 |

On the ten outside cases, choosing the **first** three ties detected 2 and choosing the **last** three detected 7. Both plans used only the lengths. Including a known differing tie detected all 10, but finding that tie used the full list first. On a [separate 166-to-151 grid](experiments/check_baselines.py), both fixed plans missed changes at 55, 95 and 115.

If you control the arithmetic, [try multiplying first](evidence/README.md#change-the-order-of-operations). For untested lengths, the integer reference avoids floating-point division entirely.

## What do three bits prove?

Suppose both endpoint IDs are trusted. A competing sampler follows one straight line, with any slope and intercept. It must either always round down or always round to nearest with ties to even.

At the exact ties in this example, rounding alternates up and down. Three alternating ties pin the competing line from both sides. Under those assumptions, the [first three even bits](docs/PROOF-MAP.md#why-three-bits-work) determine all 61 IDs. Even two additional full IDs can leave an alternative. The rounded-step result violates the straight-line model, so passing that test proves too little about this processor. The [shifted check](formal/Mapping/Grid.lean#L102-L150) covers the two model families plus this particular extra list.

## Limits

A change at an unread slot can escape either check. A change by two can even preserve the bit at a slot you read. The theorem assumes exact markers and known endpoints. It does not verify the processor, infer presentation timestamps or predict model accuracy. A separate [reconstruction algorithm](src/cadence.py) assuming either rounding model returns wrong IDs at slots 15 and 35 on this measured list.

## Reproduce or change the comparison

Replace the three example IDs with your sampler's full list, excluding padding. The [integration guide](AGENTS.md) gives the input checks, a new grid, the two CPU environments and the commands to regenerate the [CSV](evidence/sweep.csv) and [replay Lean](docs/PROOF-MAP.md#build-and-replay).

## Credits and terms

Nick Oak · OpenAI Codex assisted with mathematics, formalization, software and writing. This work has not been peer reviewed. [Citation](CITATION.cff) · [Prior work and notices](NOTICE)

Software, Lean and code snippets are source-available under [PolyForm Noncommercial 1.0.0](LICENSE). Original writing uses [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). For [separate commercial software terms](https://github.com/btw-research/first-miss/issues), open a non-confidential request to connect. Issues are public.
