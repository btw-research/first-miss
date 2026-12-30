"""When a rounding certificate accepts a different list.

Run with Python 3.11 or newer, using the standard library.
    python3 -BS experiments/grid.py
    python3 -BS experiments/grid.py --sweep
Optional comparison with the packages pinned in video_processors.py
    HF_HUB_OFFLINE=1 python3 -B experiments/grid.py --qwen --sweep

Counts are lengths, positions and source IDs are zero-based. Input and output
both include their endpoints. No inference, weights, or external media.
"""
import argparse
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cadence import nearest_certificate, recover_mixed


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def exact_id(inputs, outputs, i):
    """Evaluate the endpoint grid with integer division and ties to even."""
    if not all(type(value) is int for value in (inputs, outputs, i)):
        raise TypeError("integer lengths and position required")
    if not (2 <= outputs <= inputs and 0 <= i < outputs):
        raise ValueError("expected 2 <= outputs <= inputs and 0 <= i < outputs")
    n, k = inputs - 1, outputs - 1
    a, r = divmod(i * n, k)
    return a + int(2 * r > k or (2 * r == k and a % 2 == 1))


def compare_ids(inputs, outputs, ids):
    """Compare every source ID to the exact grid, returning (slot, expected, actual)."""
    if type(outputs) is not int or outputs < 2:
        raise ValueError("at least two outputs required")
    if len(ids) != outputs:
        raise ValueError("supply exactly one source ID per logical output")
    differences = []
    for i, actual in enumerate(ids):
        expected = exact_id(inputs, outputs, i)
        if actual != expected:
            differences.append((i, expected, actual))
    return differences


def probe_tie(inputs, outputs, suspect):
    """Choose three parity probes including one specified half-integer tie.

    The proposal samples [0, inputs-1] at outputs equally spaced positions,
    with exact nearest-even rounding. Endpoints and the origin are trusted.
    The competing class contains all affine floor and nearest-even traces.
    One may also admit any other maps whose parity differs at suspect.

    The caller supplies the location, e.g. from an independent numerical
    implementation. There is no search for unknown corruption here.
    """
    if not all(type(t) is int for t in (inputs, outputs, suspect)):
        raise TypeError("integer lengths and position required")
    if not 2 <= outputs <= inputs or not 0 < suspect < outputs - 1:
        raise ValueError("expected 2 <= outputs <= inputs and an interior position")
    ties = gcd(inputs - 1, outputs - 1)
    step = (outputs - 1) // ties
    if ties < 3 or step % 2:
        raise ValueError("proposal needs at least three half-integer ties")
    first = step // 2
    j, residue = divmod(suspect - first, step)
    if residue:
        raise ValueError("suspect is not a tie")
    # Keep the initial triple if possible. Otherwise keep two initial
    # probes and put the suspected tie last, preserving alternation.
    order = (0, 1, 2) if j < 3 else ((1, 2, j) if j % 2 else (0, 1, j))
    return {first + step * s: 0 for s in order}


def simulated_ids(inputs, outputs):
    """A binary64 step followed by binary64 products and even rounding."""
    step = (inputs - 1) / (outputs - 1)
    return [round(i * step) for i in range(outputs - 1)] + [inputs - 1]


def fits(ids, *, even):
    """Exact feasibility by eliminating the common intercept.

    For i < j the admissible slope lies between (y_j-y_i +/- 1)/(j-i).
    Endpoints are excluded for floor. Nearest even admits equality only
    when both IDs are even. Intersect by integer cross-products.
    """
    low = high = None
    for j in range(1, len(ids)):
        for i in range(j):
            d, rise = j - i, ids[j] - ids[i]
            excluded = not even or bool((ids[i] | ids[j]) & 1)
            lo, hi = rise - 1, rise + 1
            if low is None or lo * low[1] > low[0] * d:
                low = (lo, d, excluded)
            elif lo * low[1] == low[0] * d and excluded:
                low = (lo, d, True)
            if high is None or hi * high[1] < high[0] * d:
                high = (hi, d, excluded)
            elif hi * high[1] == high[0] * d and excluded:
                high = (hi, d, True)
            gap = low[0] * high[1] - high[0] * low[1]
            if gap > 0 or (gap == 0 and (low[2] or high[2])):
                return False
    return True


def accepts(plan, read):
    return all(read(i) == bit for i, bit in plan.items())


def strategy(inputs, outputs):
    return nearest_certificate(
        outputs - 1, Fraction(inputs - 1, outputs - 1), 0,
        origin=0, total=inputs - 1,
    )


def case(processor=None):
    sim = simulated_ids(67, 61)
    exact = [round(Fraction(66*i, 60)) for i in range(61)]
    check(compare_ids(67, 61, exact) == [], "integer and rational baselines disagree")
    if processor is None:
        def read(i):
            return sim[i] % 2

        def audit():
            return sim

        print("Binary64 simulation, 67 inputs, 61 outputs")
    else:
        from video_processors import patches

        read, audit = patches(processor, 67, 61, report=(25, 35, 55))
        print("Qwen3-VL packed pixels, 67 inputs, 61 logical outputs")

    old = strategy(67, 61)
    new = probe_tie(67, 61, 55)
    check(list(old) == [5, 15, 25] and list(new) == [15, 25, 55], "plans changed")
    check(all(accepts(p, lambda i: exact[i] % 2) for p in (old, new)), "ideal fails")
    accepted = [accepts(p, read) for p in (old, new)]

    # Recovery is a separate experiment. Its model excludes this trace.
    recovered = recover_mixed(60, read, origin=0, total=66)
    ids = audit()
    differences = compare_ids(67, 61, ids)
    print("Full comparison (slot, exact ID, returned ID)", differences)
    check(ids == sim, "processor no longer matches this simulation")
    check(accepted == [True, False], "measured parity changed")
    check(differences == [(55, 60, 61)], "grid changed")
    check([ids[i] for i in (25, 35, 55)] == [28, 38, 61], "witness changed")
    check(fits(exact, even=True) and not fits(exact, even=False), "ideal class")
    check(not any(fits(ids, even=b) for b in (False, True)), "measured class")
    wrong = [i for i, x in enumerate(ids) if x != recovered.source(i)]
    check(wrong == [15, 35], "recovery output changed")
    print(f"Slot 55 lands at {55 * Fraction(66, 60)} exactly or {55 * (66 / 60)!r} with a rounded step.")
    print("Probes 5 15 25 accept both. Probes 15 25 55 accept only the exact grid.")
    print("Separate recovery disagrees at slots", wrong)

    # A different substitution avoids both probe sets. Keep the endpoints.
    changed = exact.copy()
    changed[35] = 39
    check(compare_ids(67, 61, changed) == [(35, 38, 39)], "control discrepancy")
    check(all(accepts(p, lambda i: changed[i] % 2) for p in (old, new)), "control failed")
    print("Negative control changes ID 38 to 39 at slot 35. Both probe sets accept.")


def sweep(processor=None):
    """Enumerate all 2 <= output count <= input count <= 129."""
    totals = Counter()
    for inputs in range(2, 130):
        if processor is not None:
            from transformers.video_utils import VideoMetadata
            meta = VideoMetadata(total_num_frames=inputs, fps=30)
        for outputs in range(2, inputs + 1):
            ids = simulated_ids(inputs, outputs)
            if processor is not None:
                real = processor.sample_frames(meta, num_frames=outputs).tolist()
                check(ids == real, (inputs, outputs, "sample_frames changed"))
            exact = [exact_id(inputs, outputs, i) for i in range(outputs)]
            if ids == exact:
                totals["exact"] += 1
                continue
            changed = [i for i in range(outputs) if ids[i] != exact[i]]
            old = strategy(inputs, outputs)
            hit = accepts(old, lambda i: ids[i] % 2)
            if fits(ids, even=False):
                totals["other floor"] += 1
                check(not hit, (inputs, outputs, "accepted another floor word"))
                continue
            check(not fits(ids, even=True), "unexpected nearest-even-only fit")
            totals["outside"] += 1
            totals["outside accepted"] += int(hit)
            for i in changed:
                trial = probe_tie(inputs, outputs, i)
                check(i in trial and len(trial) == len(old) == 3, "probe count")
                check(accepts(trial, lambda j: exact[j] % 2), "proposal rejected")
                check(not accepts(trial, lambda j: ids[j] % 2), "alternative accepted")
            print(inputs, outputs, "changed", changed, "original accepts", hit)
    check(totals == {"exact": 8108, "other floor": 138, "outside": 10,
                     "outside accepted": 8}, totals)
    print("8256 grids. 8108 exact, 138 other floor, 10 outside, 8 of those accepted.")
    print("Selecting a known differing tie rejects all 10 outside cases.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sweep", action="store_true", help="run all 8256 small grids")
    p.add_argument("--qwen", action="store_true", help="compare with Transformers on CPU")
    args = p.parse_args()
    if sys.float_info.radix != 2 or sys.float_info.mant_dig != 53:
        raise SystemExit("Use a Python build with binary64 floats")
    if not __debug__:
        raise SystemExit("Run without -O. The optional pixel audit requires assertions.")
    processor = None
    if args.qwen:
        import numpy
        import torch
        import transformers
        from video_processors import Qwen3VLVideoProcessor

        torch.set_num_threads(1)
        print("NumPy", numpy.__version__, "torch", torch.__version__,
              "Transformers", transformers.__version__)
        processor = Qwen3VLVideoProcessor(fps=None)
    case(processor)
    if args.sweep:
        sweep(processor)


if __name__ == "__main__":
    main()
