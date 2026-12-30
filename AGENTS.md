# Integrate First Miss

A video pipeline can switch frames silently after an arithmetic change.
Decide which frame IDs the caller promised. For exact endpoint interpolation,
check the full ID list first. Keep a smaller test for a known issue only
after verifying its assumptions.

## Connect the sampler

Use Python 3.11 or newer, binary64 floats and assertions enabled. Work at
the checkout root. No installation is needed for the comparison. Give
[the command](examples/compare_ids.py) the source count, output count and
one source ID per output. From another project, call the script by its
absolute path in a subprocess.

```sh
python3 -BS examples/compare_ids.py 6 3 0 3 5
python3 -BS examples/compare_ids.py 6 3 0 2 5
```

The first reports `[(1, 2, 3)]` and the second prints `[]`. A successful
command can report a difference. For an automated gate check the returned
list in [Python](src/grid.py).

```python
from src.grid import compare_ids, exact_id, simulated_ids

inputs, outputs = 67, 61
ids = simulated_ids(inputs, outputs)  # Replace with your sampler's IDs.
assert exact_id(inputs, outputs, 55) == 60
differences = compare_ids(inputs, outputs, ids)
assert differences == [(55, 60, 61)]
```

Keep [the package](src/) together for relative imports. Only import the
optional video module in the processor environment. The root [cadence](cadence.py)
and [video processor](video_processors.py) modules and the earlier
[test command](experiments/check_grid.py) preserve previous entry points.

- Both counts include the endpoints. Require `2 ≤ outputs ≤ inputs` and
  an ordered list or tuple of Python integers in `[0, inputs)`. Use `tolist()` on integer
  tensors. Never round timestamps or cast floats to fabricate IDs.
- Keep the order and every logical slot, including duplicates. Remove only
  verified padding. Extra IDs, booleans,
  mappings, sets, out-of-range IDs or a missing slot are input errors. Fix the capture and rerun.
- Each tuple gives zero-based slot, exact ID and returned ID. An empty list
  means all IDs match this rule. Require that empty list in CI. The command
  exits successfully even when IDs differ. Compare old and new outputs against the
  same agreed reference.
- Preserve the numbering origin. If a sampler rounds within a clip, subtract
  the clip start from each recorded ID before testing the relative list.
  If the contract calls for nearest-even rounding of exact absolute
  positions, import `Fraction` from `fractions`. Compare the complete
  ordered list with `[round(start + Fraction(i * (inputs - 1), outputs - 1)) for i in range(outputs)]`
  using the integer start. [An odd offset](APPLICATIONS.md#check-where-frame-numbering-starts)
  can change the answer at ties. Reserve `fits` for unknown lines.
- Try 166 inputs and 151 outputs. The simulation gives
  `[(55, 60, 61), (95, 104, 105), (115, 126, 127)]`. Check independently
  with `round(Fraction(i * 165, 150))` for each slot `i` from 0 through 150,
  using `from fractions import Fraction`.

## Test an unknown rounding rule

Use [`fits`](src/grid.py) for [an observed list](APPLICATIONS.md#can-one-rounding-rule-explain-my-log)
of at least two integer IDs. Test with `even=False` for floor and `even=True`
for nearest with even ties. Each test permits its own real slope and
intercept. It checks all pairs of slots in the worst case, so a full
comparison to a known proposal is cheaper on long logs. The function
checks logical consistency, without enforcing the bounds of any particular
source video. Reject malformed logs first.

## Use a marker when the full list is unavailable

A known tie at slot 55 suggests a one-bit regression test. For the
conditional three-bit check use the following plan.

```python
from src.grid import probe_tie

assert probe_tie(67, 61, 55) == {15: 0, 25: 0, 55: 0}
```

Read ID parity at these slots. The dictionary gives the expected bits.
Require trusted endpoints, at least three exact ties and an interior
suspect tie. Catch `ValueError` and fall back to full IDs when no such
plan exists. Changing ID 38 to 39 at slot 35 escapes this plan.

[`src/cadence.py`](src/cadence.py) supports reconstruction under the two
rounding models. The measured 67-to-61 list fits neither. Reconstruction
then misses slots 15 and 35. If calling `certificate` for a floor rule
without `total`, verify that all competing slopes lie in `[base, base + 1]`.
Otherwise even a complete parity trace can be ambiguous. The floors of
`i/2` and `5*i/2` differ by `2*i`.

## Check a change to the arithmetic

Use a new temporary directory. The commands print to standard output.
Only `--csv` writes a results file. It refuses an existing path.

```sh
work=$(mktemp -d)
python3 -BS experiments/grid.py --sweep --csv "$work/sweep.csv"
cmp evidence/sweep.csv "$work/sweep.csv"
python3 -BS tests/check_grid.py
python3 -BS experiments/check_baselines.py
```

Expect 8,108 exact, 138 other floor and 10 outside. Eight outside lists
pass the original check. [Independent tests](tests/check_grid.py) enumerate
324 short cases and 4,257 tie placements. The [baseline comparison](experiments/check_baselines.py)
uses both fixed plans and integer multiplication before division.
Review the [per-grid differences](evidence/README.md) if anything changes.

## Change the processor version

Use a fresh Linux x86-64 Python 3.12 environment per version. The installs
download CPU wheels including PyTorch. The experiment uses synthetic
frames without media files, network inference or model weights. Run from
the checkout root using the same `work` directory.

```sh
for v in 5.5.0 5.27.1
do
  python3.12 -m venv "$work/env-$v"
  py="$work/env-$v/bin/python"
  "$py" -m pip install --index-url https://download.pytorch.org/whl/cpu torch==2.11.0+cpu torchvision==0.26.0+cpu
  "$py" -m pip install numpy==2.4.4 "transformers==$v"
  HF_HUB_OFFLINE=1 "$py" -B experiments/grid.py --qwen --sweep --csv "$work/$v.csv"
  cmp evidence/sweep.csv "$work/$v.csv"
done
```

Check `Slot 55 decoded RGB (255, 61, 0) -> ID 61, metadata 61.`
[The decoder](src/video_processors.py) checks temporal patch size,
parity, metadata and padding. Only the 67-to-61 case uses the pixel path.
The sweep compares `sample_frames` to the simulation. A changed layout,
normalization, blending or temporal policy needs a new control.

## Change a theorem or assumption

Read the [nine results and their scope](docs/PROOF-MAP.md) and run the
[build and replay](docs/PROOF-MAP.md#build-and-replay) from a clean
checkout. Lean 4.19.0 and mathlib need several GiB and network access on
first setup. Lake writes under `formal/.lake`. Check 91 public roots and
392 safe local declarations. The [formal statements](formal/Mapping/Grid.lean)
take the measured IDs as input. They do not verify Python, floating-point
execution or model predictions.

[Decisions](APPLICATIONS.md) · [Citation](CITATION.cff) · [Software license](LICENSE) · [Terms and attribution](NOTICE)
