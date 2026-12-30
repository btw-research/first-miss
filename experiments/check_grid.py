"""Independent exact controls for the grid experiment. Python 3.11+, standard library."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import grid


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
    for args in ((1, 1, 0), (7, 10, 0), (67, 61, -1), (67, 61, 61), (67, 61, 55.0)):
        try:
            grid.exact_id(*args)
        except (ValueError, TypeError):
            continue
        raise AssertionError(("expected a grid error", args))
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


if __name__ == "__main__":
    check_case()
    controls()
