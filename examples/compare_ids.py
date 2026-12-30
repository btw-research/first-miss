"""Compare source IDs with exact nearest-even interpolation between endpoints.

Try python3 -BS examples/compare_ids.py 6 3 0 3 5
The synthetic sampler picked 3 at the midpoint. The exact tie goes to 2.
Replace the two counts and the complete list of logical IDs with your own.
"""

import argparse
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from src.grid import compare_ids, probe_tie


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=int, help="number of source frames")
    parser.add_argument("outputs", type=int, help="number of logical output frames")
    parser.add_argument("ids", type=int, nargs="+", metavar="ID",
                        help="zero-based source IDs in output order, without padding")
    args = parser.parse_args(argv)
    try:
        differences = compare_ids(args.inputs, args.outputs, args.ids)
    except (TypeError, ValueError) as error:
        parser.error(str(error))

    print("Differences (slot, exact, actual)", differences)
    if not differences:
        return

    if args.ids[0] != 0 or args.ids[-1] != args.inputs - 1:
        print("No three-probe plan. The endpoints disagree.")
        return

    # A mismatch outside a tie can precede one we can guard with parity.
    reason = "All mismatches preserve parity."
    for slot, exact, actual in differences:
        if exact % 2 == actual % 2:
            continue
        try:
            plan = probe_tie(args.inputs, args.outputs, slot)
        except ValueError as error:
            reason = f"The {error}."
            continue
        print(f"Expected parity by slot, targeting mismatch {slot}", plan)
        return
    if reason == "The suspect is not a tie.":
        reason = "No parity-changing mismatch is a tie."
    print("No three-probe plan.", reason)


if __name__ == "__main__":
    main()
