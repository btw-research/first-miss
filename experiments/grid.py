"""When a rounding certificate accepts a different list.

Run with Python 3.11 or newer, using the standard library.
    python3 -BS experiments/grid.py
    python3 -BS experiments/grid.py --sweep
    python3 -BS experiments/grid.py --sweep --csv sweep.csv
Optional comparison with the packages pinned in src/video_processors.py
    HF_HUB_OFFLINE=1 python3 -B experiments/grid.py --qwen --sweep

Counts are lengths, positions and source IDs are zero-based. Input and output
both include their endpoints. No inference, weights, or external media.
"""
import argparse
from collections import Counter
import csv
from fractions import Fraction
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.cadence import nearest_certificate, recover_mixed
from src.grid import (
    accepts,
    check,
    compare_ids,
    exact_id,
    fits,
    probe_tie,
    simulated_ids,
    strategy,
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
        from src.video_processors import patches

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


def sweep(processor=None, *, csv_path=None):
    """Enumerate all 2 <= output count <= input count <= 129.

    CSV rows follow increasing input count, then output count. Three aligned
    JSON arrays give changed slots and their exact and actual IDs. Exact grids
    skip the original probes, so their acceptance field reads "skipped".
    """
    totals = Counter()
    rows = []
    for inputs in range(2, 130):
        if processor is not None:
            from transformers.video_utils import VideoMetadata
            meta = VideoMetadata(total_num_frames=inputs, fps=30)
        for outputs in range(2, inputs + 1):
            ids = simulated_ids(inputs, outputs)
            if processor is not None:
                real = processor.sample_frames(meta, num_frames=outputs).tolist()
                check(isinstance(real, list) and len(real) == outputs
                      and all(type(i) is int for i in real),
                      (inputs, outputs, "expected one integer ID per output"))
                check(ids == real, (inputs, outputs, "sample_frames changed"))
            exact = [exact_id(inputs, outputs, i) for i in range(outputs)]
            if ids == exact:
                totals["exact"] += 1
                if csv_path is not None:
                    rows.append((inputs, outputs, "exact", "[]", "[]", "[]", "skipped"))
                continue
            changed = [i for i in range(outputs) if ids[i] != exact[i]]
            old = strategy(inputs, outputs)
            hit = accepts(old, lambda i: ids[i] % 2)
            if fits(ids, even=False):
                group = "other floor"
                check(not hit, (inputs, outputs, "accepted another floor word"))
            else:
                check(not fits(ids, even=True), "unexpected nearest-even-only fit")
                group = "outside"
                totals["outside accepted"] += int(hit)
                for i in changed:
                    trial = probe_tie(inputs, outputs, i)
                    check(i in trial and len(trial) == len(old) == 3, "probe count")
                    check(accepts(trial, lambda j: exact[j] % 2), "proposal rejected")
                    check(not accepts(trial, lambda j: ids[j] % 2), "alternative accepted")
                print(inputs, outputs, "changed", changed, "original accepts", hit)
            totals[group] += 1
            if csv_path is not None:
                rows.append((inputs, outputs, group, json.dumps(changed),
                             json.dumps([exact[i] for i in changed]),
                             json.dumps([ids[i] for i in changed]), json.dumps(hit)))
    check(totals == {"exact": 8108, "other floor": 138, "outside": 10,
                     "outside accepted": 8}, totals)
    if csv_path is not None:
        check(len(rows) == 8256, "incomplete sweep export")
        with Path(csv_path).open("x", encoding="utf-8", newline="") as stream:
            writer = csv.writer(stream, lineterminator="\n")
            writer.writerow(("inputs", "outputs", "class", "changed_slots",
                             "exact_ids", "actual_ids", "original_accepts"))
            writer.writerows(rows)
    print("8256 grids. 8108 exact, 138 other floor, 10 outside, 8 of those accepted.")
    print("Selecting a known differing tie rejects all 10 outside cases.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sweep", action="store_true", help="run all 8256 small grids")
    p.add_argument("--csv", type=Path, metavar="PATH",
                   help="write every --sweep result to a new CSV file")
    p.add_argument("--qwen", action="store_true", help="compare with Transformers on CPU")
    args = p.parse_args()
    if args.csv is not None:
        if not args.sweep:
            p.error("--csv requires --sweep")
        if args.csv.exists():
            p.error(f"refusing to overwrite {args.csv}")
    if sys.float_info.radix != 2 or sys.float_info.mant_dig != 53:
        raise SystemExit("Use a Python build with binary64 floats")
    if not __debug__:
        raise SystemExit("Run without -O. The optional pixel audit requires assertions.")
    processor = None
    if args.qwen:
        import numpy
        import torch
        import transformers
        from src.video_processors import Qwen3VLVideoProcessor

        torch.set_num_threads(1)
        print("NumPy", numpy.__version__, "torch", torch.__version__,
              "Transformers", transformers.__version__)
        processor = Qwen3VLVideoProcessor(fps=None)
    case(processor)
    if args.sweep:
        sweep(processor, csv_path=args.csv)


if __name__ == "__main__":
    main()
