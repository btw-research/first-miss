# Frame selection evidence

## Count the changed grids

[The CSV](sweep.csv) has one row for each pair of input and output counts
with `2 ≤ outputs ≤ inputs ≤ 129`. Read `changed_slots`, `exact_ids` and
`actual_ids` as aligned JSON arrays of differences. At 67 inputs and 61
outputs they are `[55]`, `[60]` and `[61]`.

The simulation stores the step in binary64, multiplies by the slot,
rounds to nearest with ties to even and fixes the final endpoint.
The [driver](../experiments/grid.py) stops if the processor's index routine
differs on any grid. The CSV records one copy of the common results.

- `exact` means the complete list matches the integer reference. The
  last column reads `skipped`.
- `other floor` means a different list can be explained by rounding a
  straight line down. All 138 failed the original checks.
- `outside` means neither straight-line rounding rule fits. The original
  checks passed 8 of these 10. See the [classification test](../docs/PROOF-MAP.md#how-the-sweep-classifies-lists).

Count the rows from the repository root with the standard library.

```sh
python3 -BS - <<'PY'
import csv
from collections import Counter

with open("evidence/sweep.csv", newline="") as f:
    counts = Counter((r["class"], r["original_accepts"]) for r in csv.DictReader(f))
for pair, count in sorted(counts.items()):
    print(*pair, count)
PY
```

```text
exact skipped 8108
other floor false 138
outside false 2
outside true 8
```

Each pair of lengths gets equal weight. Multiple changes count as one
changed grid. No traffic or video corpus was sampled.

## Change the order of operations

The [last three ties](../experiments/check_baselines.py) missed 100 → 91, 117 → 57 and 117 → 113. On a separate 166 → 151 grid, **both fixed plans pass**. They check slots 5, 15, 25 and 125, 135, 145. The rounded step changes IDs at slots 55, 95 and 115.

**If you control the arithmetic**, try multiplying first. With `n = inputs - 1` and `k = outputs - 1`, Python’s `round((i * n) / k)` matched every exact ID on all 8,256 grids. The product is an integer. In this range binary64 represents every half-integer exactly. Every non-tie is at least $1/(2k) \geq 1/256$ from the nearest half-integer, well above the division error. This bound only covers the small sweep.

The [independent controls](../tests/check_grid.py) check 324 small feasibility cases and 4,257 choices of a suspect tie. See the [recorded counts](grid-control.txt) and [classification argument](../docs/PROOF-MAP.md#how-the-sweep-classifies-lists).

## Read the pixels

The optional CPU experiment sends 67 synthetic frames through the Qwen3-VL video processor with spatial resizing disabled. It uses no video files, model weights or inference. The [pixel reader](../src/video_processors.py) paints each source ID $t$ with three bytes.

| Channel | Input byte | What it tells us |
|---|---|---|
| Red | `255 * (t % 2)` | Parity from the sign of one normalized sample |
| Green | `t % 256` | Low byte of the ID |
| Blue | `t // 256` | High byte of the ID |

After the sparse reads, the audit reverses normalization at one spatial sample per temporal slot in the packed output. It recovers the ID as `green + 256 * blue`, checks red parity and compares every decoded ID with the processor metadata. The 62nd packed slot repeats the final frame to complete a pair. Only 61 logical IDs enter the grid comparison.

At slot 55 the two candidate colors are `(0, 60, 0)` and `(255, 61, 0)`. On Linux x86-64 with Python 3.12.3, [both processor versions](grid-linux.txt) gave the same decoded bytes and metadata.

```text
Slot 55 decoded RGB (255, 61, 0) -> ID 61, metadata 61.
```

Earlier Apple silicon runs with Python 3.14.6 also recovered ID 61 for [Transformers 5.5.0](grid.txt) and [5.27.1](grid-5.27.1.txt).

See the sampling expressions in [5.5.0](https://github.com/huggingface/transformers/blob/v5.5.0/src/transformers/models/qwen3_vl/video_processing_qwen3_vl.py#L164) and [5.27.1](https://github.com/huggingface/transformers/blob/v5.27.1/src/transformers/models/qwen3_vl/video_processing_qwen3_vl.py#L183), the [NumPy grid implementation](https://github.com/numpy/numpy/blob/v2.4.4/numpy/_core/function_base.py#L120-L175) and its [rounding rules](https://numpy.org/doc/2.4/reference/generated/numpy.round.html). The result concerns frame selection in these configurations. Other backends can evaluate the grid differently.

[Reproduce the runs](../AGENTS.md) · [Overview](../README.md) · [Terms](../NOTICE)
