"""Independent exact controls for the grid experiment. Python 3.11+, standard library."""
from contextlib import redirect_stderr, redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from examples.compare_ids import main as compare_cli
from src import grid


def realized(ids, even):
    """Exhaustive rational arrangement for short words only.

    At slope a every admissible intercept interval has endpoints y-i*a
    and y-i*a+1. These endpoints change order only at a pairwise crossing.
    Inspect the crossings and all intervening cells, including the exterior.
    """
    walls = [(n + h, i) for i, n in enumerate(ids) for h in (0, 1)]
    cuts = sorted({Q(x-y, i-j) for x, i in walls for y, j in walls if i < j})
    rates = [cuts[0] - 1, cuts[-1] + 1, *cuts]
    rates.extend((a+b)/2 for a, b in zip(cuts, cuts[1:]))
    for a in rates:
        lower = max(n-i*a for i, n in enumerate(ids))
        upper = min(n+1-i*a for i, n in enumerate(ids))
        if lower > upper:
            continue
        b = (lower + upper) / 2
        predicted = [round(b+i*a-Q(1, 2)) if even else (b+i*a)//1
                     for i in range(len(ids))]
        if tuple(predicted) == ids:
            return True
    return False


def check_case():
    """Compare the two implementations to independent nearest-even rounding."""
    exact = [round(Q(i * 66, 60)) for i in range(61)]
    if grid.compare_ids(67, 61, exact):
        raise AssertionError("exact list rejected")
    for short in (exact[:-1], exact + [66]):
        try:
            grid.compare_ids(67, 61, short)
        except ValueError:
            continue
        raise AssertionError("expected a length error")
    # Booleans and integral floats can compare equal to the expected IDs.
    for ids, error in (
        ([False, 1], TypeError), ([0, True], TypeError), ([0, 1.0], TypeError),
        ({0: 1, 1: 0}, TypeError), ({0, 1}, TypeError), (bytes([0, 1]), TypeError),
        (["0", 1], TypeError), ([0, None], TypeError),
        ([-1, 1], ValueError), ([0, 2], ValueError),
    ):
        try:
            grid.compare_ids(2, 2, ids)
        except error:
            continue
        raise AssertionError(("expected a source ID error", ids))
    for bad_id in ("-1", "2", "1.0", "True"):
        with redirect_stderr(StringIO()):
            try:
                compare_cli(["2", "2", "0", bad_id])
            except SystemExit as error:
                if error.code == 2:
                    continue
                raise
        raise AssertionError(("CLI accepted an invalid source ID", bad_id))
    for args in ((1, 1, 0), (7, 10, 0), (67, 61, -1), (67, 61, 61), (67, 61, 55.0)):
        try:
            grid.exact_id(*args)
        except (ValueError, TypeError):
            continue
        raise AssertionError(("expected a grid error", args))
    for counts in ((2, 0), (0, 2), (4, 1), (3, 4), (4.0, 3), (True, 2)):
        for function in (grid.simulated_ids, grid.strategy):
            try:
                function(*counts)
            except (ValueError, TypeError):
                continue
            raise AssertionError(("accepted invalid counts", counts))
    for bad in ([], [0], [False, 1], [0, 1.0], {0, 1}, {0: 1, 1: 0}, b"01"):
        try:
            grid.fits(bad, even=True)
        except (ValueError, TypeError):
            continue
        raise AssertionError(("invalid list in feasibility test", bad))
    for ids, possible in (([0, 2, 3, 4, 6, 8, 9], (False, True)),
                          ([0, 2, 3, 5, 6, 8, 9], (True, True))):
        for even in (False, True):
            if grid.fits(ids, even=even) != possible[even] or realized(tuple(ids), even) != possible[even]:
                raise AssertionError(("rounding model", ids, even))
    clip = [round(Q(i * 15, 6)) for i in range(7)]
    for start in (40, 41):
        ids = [start + k for k in clip]
        if grid.fits(ids, even=False) or grid.fits(ids, even=True) != (start == 40):
            raise AssertionError(("absolute origin", start))
        if grid.compare_ids(16, 7, [k - start for k in ids]):
            raise AssertionError(("relative origin", start))
        if [round(start + Q(i * 15, 6)) for i in range(7)] == ids and start == 41:
            raise AssertionError("odd translation should reverse the ties")
    absolute = [round(3 + Q(i * 14, 4)) for i in range(5)]
    shifted = [round(Q(31, 10) + Q(i * 14, 4)) for i in range(5)]
    if absolute != [3, 6, 10, 14, 17] or shifted != [3, 7, 10, 14, 17]:
        raise AssertionError("absolute grid and shifted intercept")
    if not grid.fits(shifted, even=True):
        raise AssertionError("a different starting position is feasible")
    old = grid.strategy(67, 61)
    new = grid.probe_tie(67, 61, 55)
    for slot, actual, expected, passes in (
        (55, 61, 60, (True, False)),
        (35, 39, 38, (True, True)),
    ):
        ids = exact.copy()
        ids[slot] = actual
        if grid.compare_ids(67, 61, ids) != [(slot, expected, actual)]:
            raise AssertionError(("full ID comparison", slot))
        if tuple(grid.accepts(p, lambda i: ids[i] % 2) for p in (old, new)) != passes:
            raise AssertionError(("parity comparison", slot))
    for first in (5, 6):
        # Slot 4 changes parity for 5 but is not a tie. For 6 it keeps parity.
        ids = exact.copy()
        ids[4], ids[55] = first, 61
        output = StringIO()
        with redirect_stdout(output):
            compare_cli(["67", "61", *map(str, ids)])
        lines = output.getvalue().splitlines()
        if lines != [
            f"Differences (slot, exact, actual) [(4, 4, {first}), (55, 60, 61)]",
            "Expected parity by slot, targeting mismatch 55 {15: 0, 25: 0, 55: 0}",
        ]:
            raise AssertionError(("later mismatch", lines))
    print("Full ID comparison and substitution controls passed")


def controls():
    runs = 0
    for drifts in product((-1, 0, 1), repeat=4):
        for start in (0, 1):
            values = [start]
            for d in drifts:
                values.append(values[-1]+d)
            ids = tuple(values)
            for even in (False, True):
                if grid.fits(ids, even=even) != realized(ids, even):
                    raise AssertionError((ids, even))
                runs += 1
    print(f"{runs} short-word feasibility checks passed")
    for args in [(67, 61, 0), (67, 61, 56), (67, 61, 60), (5, 8, 1),
                 (100, 4, 1), (26, 23, 11), (10.0, 7, 1)]:
        try:
            grid.probe_tie(*args)
        except (ValueError, TypeError):
            continue
        raise AssertionError(("expected rejection", args))
    triples = 0
    for m in range(1, 129):
        for k in range(1, m+1):
            ties = [i for i in range(1, k) if (2*i*m) % (2*k) == k]
            if len(ties) < 3:
                continue
            for i in ties:
                bits = grid.probe_tie(m+1, k+1, i)
                errors = [2*(k*round(Q(j*m, k)) - j*m) for j in bits]
                if i not in bits or errors not in ([k,-k,k], [-k,k,-k]):
                    raise AssertionError((m, k, i, errors))
                if any(round(Q(j*m, k)) % 2 != b for j,b in bits.items()):
                    raise AssertionError((m,k,bits))
                triples += 1
    print(f"{triples} placements checked by exact rational arithmetic")


def main():
    check_case()
    controls()


if __name__ == "__main__":
    main()
