"""Compare two fixed three-bit checks and a check given a differing slot.

Run with python3 -BS experiments/check_baselines.py from the repository root.
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src import grid


def compare(inputs, outputs):
    """Check product-first rounding on every grid. Score probes only outside both models."""
    n, k = inputs - 1, outputs - 1
    exact = [grid.exact_id(inputs, outputs, i) for i in range(outputs)]
    product_first = [round((i * n) / k) for i in range(outputs)]
    grid.check(product_first == exact, (inputs, outputs, "product-first rounding"))

    # Freeze both plans from the lengths alone. Every exact tie rounds to an even ID.
    ties = [i for i in range(1, k) if 2 * ((i * n) % k) == k]
    first = dict.fromkeys(ties[:3], 0)
    last = dict.fromkeys(ties[-3:], 0)

    ids = grid.simulated_ids(inputs, outputs)
    if ids == exact or grid.fits(ids, even=False) or grid.fits(ids, even=True):
        return None
    grid.check(len(ties) >= 3, (inputs, outputs, "too few ties"))
    grid.check(first == grid.strategy(inputs, outputs), (inputs, outputs, "first plan"))

    # Only the third plan gets to see a discrepancy before choosing its slots.
    differences = grid.compare_ids(inputs, outputs, ids)
    known = grid.probe_tie(inputs, outputs, differences[0][0])
    plans = first, last, known
    for plan in plans:
        grid.check(len(plan) == 3 and grid.accepts(plan, lambda i: exact[i] % 2),
                   (inputs, outputs, "invalid plan", plan))
    detected = tuple(not grid.accepts(plan, lambda i: ids[i] % 2) for plan in plans)
    return differences, detected


def main():
    if sys.float_info.radix != 2 or sys.float_info.mant_dig != 53:
        raise SystemExit("Use a Python build with binary64 floats")
    grids = 0
    outside = {}
    for inputs in range(2, 130):
        for outputs in range(2, inputs + 1):
            result = compare(inputs, outputs)
            grids += 1
            if result is not None:
                outside[inputs, outputs] = result[1]

    counts = tuple(sum(column) for column in zip(*outside.values()))
    missed = [pair for pair, (_, last, _) in outside.items() if not last]
    grid.check((grids, len(outside), counts) == (8256, 10, (2, 7, 10)), (grids, outside))
    grid.check(missed == [(100, 91), (117, 57), (117, 113)], missed)
    print(f"Product before division matched the exact IDs on all {grids} grids.")
    print(f"Detections on {len(outside)} outside grids (first, last, known)", counts)
    print("Last three ties missed", missed)

    holdout = compare(166, 151)
    expected = [(55, 60, 61), (95, 104, 105), (115, 126, 127)]
    grid.check(holdout == (expected, (False, False, True)), holdout)
    print("166 inputs, 151 outputs. Differences", holdout[0])
    print("Detections (first, last, known)", holdout[1])


if __name__ == "__main__":
    main()
