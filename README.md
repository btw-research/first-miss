# First Miss · Which frame lands at slot 55?

Pick 61 evenly spaced frames from a video of 67. Keep both endpoints and round to the nearest frame, breaking ties toward even. Count from zero. At output slot 55, **does the sampler return frame 60 or 61?**

| How the position is computed | Position at slot 55 | Source frame |
|---|---|---|
| Evaluate the exact fraction $55 \times 66 / 60$ | 60.5 | **60** |
| Compute the step $66/60$ in binary64, then multiply by 55 | 60.50000000000001 | **61** |

Both methods use the same tie rule. Only the first reaches a tie. The [video processor’s output pixels](#read-the-pixels) also carry frame 61. Three carefully chosen spot checks missed it.

[Try the comparison](#compare-all-the-ids) · [Move one check](#move-one-check) · [Read the argument and replay Lean](PROOF-MAP.md)

## Compare all the IDs

Use Python 3.11+ with binary64 floats and assertions enabled. From the repository root, run the standard-library simulation.

```sh
python3 -BS experiments/grid.py
```

The only difference is `[(55, 60, 61)]`. Each tuple gives the zero-based output slot, the expected source ID and the returned ID. There are 66 input intervals and 60 output intervals. The simulation fixes both endpoints and rounds each interior product to binary64 before rounding to an integer.

**Choose the contract first.** If the promise is nearest-even rounding of the exact endpoint interpolation, use the [integer reference](experiments/grid.py) to compare the full list whenever it is available. If the promise is the particular sequence of binary64 operations above, frame 61 is correct.

```python
from experiments.grid import compare_ids, exact_id, simulated_ids

ids = simulated_ids(67, 61)  # Replace with the 61 logical IDs from your sampler.
assert exact_id(67, 61, 55) == 60
assert compare_ids(67, 61, ids) == [(55, 60, 61)]
```

## Move one check

Suppose each source frame carries one marker bit, zero for even IDs and one for odd. You trust the endpoint IDs 0 and 66. You can read the marker at any output slot. The sampler is supposed to follow a single straight line, always rounding down or always rounding to nearest with even ties.

For this grid, [three alternating ties determine the whole list](PROOF-MAP.md#why-three-bits-work) under those assumptions. Even two additional full IDs would leave room for another sampler. The difficulty is that the rounded-step list falls outside both families.

| List under test | Bits at 5, 15, 25 | Bits at 15, 25, 55 | Full ID comparison |
|---|---|---|---|
| Exact interpolation | 000 · pass | 000 · pass | Pass |
| Rounded step | 000 · pass | 001 · fail | Differs at 55 |
| Exact list with ID 38 changed to 39 at slot 35 | 000 · pass | 000 · pass | Differs at 35 |

The last row is a synthetic negative control. Either plan can miss an arbitrary change elsewhere. If a numerical comparison or past failure has already identified 55, move the check at 5 there. This keeps the guarantee for the original family and catches the recorded discrepancy.

```python
from experiments.grid import probe_tie

assert probe_tie(67, 61, 55) == {15: 0, 25: 0, 55: 0}
```

Each plan uses at most three marker reads. Finding a suspect slot costs extra. If all you need is a regression test for this specific off-by-one error, one parity read at 55 suffices. The example also runs a separate [reconstruction](cadence.py) that assumes one of the two rounding rules. On the rounded-step list it returns incorrect IDs at slots 15 and 35.

The example trusts both endpoints. If you call [`certificate`](cadence.py) for a floor rule without supplying `total`, you must know that every competing slope lies in `[base, base + 1]`. Otherwise even reading every marker can fail. The IDs $\lfloor i/2\rfloor$ and $\lfloor 5i/2\rfloor$ differ by $2i$, so their parity always agrees.

## Read the pixels

The optional CPU experiment sends 67 synthetic frames through the Qwen3-VL video processor with spatial resizing disabled. It uses no video files, model weights or inference. The [pixel reader](video_processors.py) paints each source ID $t$ with three bytes.

| Channel | Input byte | What it tells us |
|---|---|---|
| Red | `255 * (t % 2)` | Parity from the sign of one normalized sample |
| Green | `t % 256` | Low byte of the ID |
| Blue | `t // 256` | High byte of the ID |

After the sparse reads, the audit reverses normalization at one spatial sample per temporal slot in the packed output. It recovers the ID as `green + 256 * blue`, checks red parity and compares every decoded ID with the processor metadata. The 62nd packed slot repeats the final frame to complete a pair. Only 61 logical IDs enter the grid comparison.

At slot 55 the two candidate colors are `(0, 60, 0)` and `(255, 61, 0)`. On Linux x86-64 with Python 3.12.3, [both processor versions](docs/runs/grid-linux.txt) gave the same decoded bytes and metadata.

```text
Slot 55 decoded RGB (255, 61, 0) -> ID 61, metadata 61.
```

On Linux x86-64, use a fresh Python 3.12 environment for each CPU comparison. For the second run, substitute `transformers==5.27.1`. Processing runs offline.

```sh
python3 -m pip install --index-url https://download.pytorch.org/whl/cpu torch==2.11.0+cpu torchvision==0.26.0+cpu
python3 -m pip install numpy==2.4.4 transformers==5.5.0
HF_HUB_OFFLINE=1 python3 -B experiments/grid.py --qwen
```

On Apple silicon, replace the first command with `python3 -m pip install torch==2.11.0 torchvision==0.26.0`. Earlier runs with Python 3.14.6 also recovered ID 61 for [Transformers 5.5.0](docs/runs/grid.txt) and [5.27.1](docs/runs/grid-5.27.1.txt).

See the sampling expressions in [5.5.0](https://github.com/huggingface/transformers/blob/v5.5.0/src/transformers/models/qwen3_vl/video_processing_qwen3_vl.py#L164) and [5.27.1](https://github.com/huggingface/transformers/blob/v5.27.1/src/transformers/models/qwen3_vl/video_processing_qwen3_vl.py#L183), the [NumPy grid implementation](https://github.com/numpy/numpy/blob/v2.4.4/numpy/_core/function_base.py#L120-L175) and its [rounding rules](https://numpy.org/doc/2.4/reference/generated/numpy.round.html). The result concerns frame selection in these configurations. Other backends can evaluate the grid differently.

## How often did the checks miss?

Run the small-grid sweep and the independent controls using the standard library.

```sh
python3 -BS experiments/grid.py --sweep
python3 -BS experiments/check_grid.py
python3 -BS experiments/check_baselines.py
```

The sweep skips further checks on an exact match. Across all **8,256** pairs with $2 \leq \text{outputs} \leq \text{inputs} \leq 129$, the rounded-step simulation gave the following results.

| Returned IDs | Grids | Accepted by the original plan |
|---|---:|---:|
| Equal to the exact grid | 8,108 | Skipped |
| Different, with a possible affine floor rule | 138 | 0 |
| Outside both affine models | 10 | 8 |

**Can you choose better slots before seeing the returned IDs?** The [comparison](experiments/check_baselines.py) fixes two plans from the grid lengths alone. Both use three consecutive ties, so the rounding directions alternate. The third plan gets to see the full list first.

| Plan (up to three reads) | Information used to choose slots | Detected among the 10 outside cases |
|---|---|---:|
| First three ties | Grid lengths | 2 |
| Last three ties | Grid lengths | 7 |
| Include a known differing tie | Full ID comparison | 10 |

The last three ties missed 100 → 91, 117 → 57 and 117 → 113. On a separate 166 → 151 grid, **both fixed plans pass**. They check slots 5, 15, 25 and 125, 135, 145. The rounded step changes IDs at slots 55, 95 and 115.

**If you control the arithmetic**, try multiplying first. With `n = inputs - 1` and `k = outputs - 1`, Python’s `round((i * n) / k)` matched every exact ID on all 8,256 grids. The product is an integer. In this range binary64 represents every half-integer exactly. Every non-tie is at least $1/(2k) \geq 1/256$ from the nearest half-integer, well above the division error. This bound only covers the small sweep.

The [independent controls](experiments/check_grid.py) check 324 small feasibility cases and 4,257 choices of a suspect tie. See the [recorded counts](docs/runs/grid-control.txt) and [classification argument](PROOF-MAP.md#how-the-sweep-classifies-lists).

To compare the processor's index routine with the simulation on every grid, append `--sweep` to the `--qwen` command. Only the 67-to-61 example goes through pixel preprocessing. The recorded runs used NumPy 2.4.4. These counts describe only those grids. The experiment measures neither real-world frequency nor model accuracy.

## Proof and credit

[Lean sources](mapping/Mapping/Grid.lean) · [Theorem map, written arguments and replay instructions](PROOF-MAP.md) · [Citation](CITATION.cff)

Nick Oak · Research and software. OpenAI Codex assisted with the mathematics, formalization, software and writing. This work has not been peer reviewed.

Software, including Lean and code snippets, is source-available under [PolyForm Noncommercial 1.0.0](LICENSE). Original writing is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE) for the scope of each license. For separate [commercial software terms](https://github.com/btw-research/first-miss/issues), open a public request without confidential information.
