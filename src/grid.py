"""Compare endpoint-inclusive frame IDs and select parity probes.

Counts include both endpoints. Slots and source IDs start at zero.
The exact grid rounds the rational position to nearest with even ties.
"""

from collections.abc import Sequence
from fractions import Fraction
from math import gcd

from .cadence import nearest_certificate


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
    """Return (slot, expected, actual) for each discrepancy.

    Supply an ordered sequence of Python ints, one per slot, each in range(inputs).
    """
    if type(outputs) is not int or outputs < 2:
        raise ValueError("at least two outputs required")
    if not isinstance(ids, Sequence) or isinstance(ids, (str, bytes, bytearray)):
        raise TypeError("supply source IDs as an ordered sequence of integers")
    if len(ids) != outputs:
        raise ValueError("supply exactly one source ID per logical output")
    differences = []
    for i, actual in enumerate(ids):
        expected = exact_id(inputs, outputs, i)
        if type(actual) is not int:
            raise TypeError("source IDs must be integers")
        if not 0 <= actual < inputs:
            raise ValueError("source IDs must be between 0 and inputs - 1")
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
    exact_id(inputs, outputs, 0)  # Validate the endpoint grid before division.
    step = (inputs - 1) / (outputs - 1)
    return [round(i * step) for i in range(outputs - 1)] + [inputs - 1]


def fits(ids, *, even):
    """Exact feasibility by eliminating the common intercept.

    For i < j the admissible slope lies between (y_j-y_i +/- 1)/(j-i).
    Endpoints are excluded for floor. Nearest even admits equality only
    when both IDs are even. Intersect by integer cross-products.
    """
    if type(even) is not bool:
        raise TypeError("choose a rounding rule with even=True or even=False")
    if not isinstance(ids, Sequence) or isinstance(ids, (str, bytes, bytearray)):
        raise TypeError("supply an ordered sequence of integer IDs")
    if any(type(i) is not int for i in ids):
        raise TypeError("supply integer IDs")
    if len(ids) < 2:
        raise ValueError("at least two IDs required")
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
    exact_id(inputs, outputs, 0)
    return nearest_certificate(
        outputs - 1, Fraction(inputs - 1, outputs - 1), 0,
        origin=0, total=inputs - 1,
    )
