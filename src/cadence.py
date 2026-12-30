"""Generate parity checks for a proposed grid and reconstruct a supported trace."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as Q
from math import gcd


def _endpoint(k, parity):
    """Lift the total displacement. parity(0)=0 and the slope is in [0,1]."""
    m, z = 1, parity(1)
    while 2*m <= k:
        # At 2*m we have 2*z, or 2*z +/- 1, distinguished as follows.
        sign = 0
        if parity(2*m):
            if z in (0, m):
                sign = 1 if z == 0 else -1
            else:
                # A half-integral offset at or before the midpoint.
                j = m // gcd(m, z) // 2
                expected = z + j*z//m
                sign = 1 if parity(m+j) != (expected & 1) else -1
        m, z = 2*m, 2*z+sign

    if k == m:
        return z
    # A length h with h*b in one known unit interval. At most four
    # such steps take an interpolated index in [0,m] to the last index.
    period = m // gcd(m, z)
    if period == 1:
        h, low = m, max(0, z-1)
    else:
        h = m//2 if period == m else (m-period)//2
        low = h*z//m
    steps = (k-m+h-1)//h
    i = k - steps*h
    y = i*z//m
    y += (y & 1) ^ parity(i)
    while i < k:
        i += h
        y += low
        y += (y & 1) ^ parity(i)
    return y


def _argmax(k, p, h, q, u, v):
    """Maximize u*i + v*floor((p*i+h)/q), 0 <= i <= k.

    Subtract whole slopes. For a positive residual, group the plateaus
    of the floor function and recurse on one endpoint of each plateau.
    The recursion follows Euclidean division. We use a stack so there
    is no Python recursion limit on the continued fraction.
    """
    stack = []
    while True:
        a, p = divmod(p, q)
        h %= q
        u += a*v
        top = (p*k+h)//q
        if not top or not u:
            if not top:
                best = k if u > 0 else 0
            else:
                best = k if v > 0 else 0
            break
        stack.append((k, p, h, q, u, v))
        shift = q-h-1 if u > 0 else q-h+p-1
        k, p, h, q, u, v = top-1, q, shift, p, v, u
    while stack:
        k, p, h, q, u, v = stack.pop()
        if u > 0:
            i = (q*best+q-h-1)//p
            other = k
        else:
            i = (q*best+q-h+p-1)//p
            other = 0
        delta = u*(i-other) + v*((p*i+h)//q - (p*other+h)//q)
        best = i if delta >= 0 else other
    return best


def _certificate(k, slope, phase):
    """Return a short rational generator and four defining observations."""
    q = slope.denominator*phase.denominator
    p = slope.numerator*phase.denominator
    h = phase.numerator*slope.denominator

    def extremes(x, side=1):
        a, b = x.as_integer_ratio()
        # Resolve ties toward the same end for both extrema.
        w = k+1
        high = _argmax(k, p, h, q, -a*w+side, b*w)
        low = _argmax(k, p, h, q, a*w+side, -b*w)
        return high, low

    # Minimize the range of z_i - x*i. The optimum has denominator <= k.
    lower, upper = Q(0), Q(1)
    for _ in range(2*k.bit_length()+1):
        mid = (lower+upper)/2
        hi, lo = extremes(mid)
        if hi > lo:
            lower = mid
        else:
            upper = mid
    rate = ((lower+upper)/2).limit_denominator(k)
    hi0, lo0 = extremes(rate, -1)
    hi1, lo1 = extremes(rate, 1)
    cert = tuple(dict.fromkeys((hi0, lo0, hi1, lo1)))
    a, b = rate.as_integer_ratio()
    shift = b*((p*hi0+h)//q) - a*hi0
    return a, b, shift, cert, (hi0, lo0, hi1, lo1)


def _clip(poly, i, y, sign, *, closed=False):
    """Clip by sign*(i*slope+phase-y) >= 0. Boundaries have zero area."""
    out = []
    prev = poly[-1]
    old = sign*(prev[0]*i+prev[1]-y)
    for point in poly:
        new = sign*(point[0]*i+point[1]-y)
        if (old < 0 < new) or (new < 0 < old):
            out.append(tuple((new*a-old*b)/(new-old) for a, b in zip(prev, point)))
        if new >= 0:
            out.append(point)
        prev, old = point, new
    if not out or (len(out) < 3 and not closed):
        raise ValueError("Empty parameter range. Check the calibration model.")
    return out


def _centroid(poly):
    area = sx = sy = Q(0)
    a, b = poly[-1]
    for x, y in poly:
        cross = a*y-b*x
        area += cross
        sx += (a+x)*cross
        sy += (b+y)*cross
        a, b = x, y
    if area <= 0:
        raise ValueError("Degenerate parameter range. Check the calibration model.")
    return sx/(3*area), sy/(3*area)


def _guard(k, rate, phase, origin, extrema):
    """Add witnesses for nearest-even alternatives at the cell vertices.

    Work in raw coordinates. y+x*i is the argument to floor, or the
    argument to nearest-even plus one half.
    """
    p, q, s, t = extrema

    def expected(i):
        return int((phase+rate*i)//1)

    # Four half-planes, including possible duplicate supports.
    sides = [(i, expected(i)+level, sense)
             for i, level, sense in ((p, 0, 1), (q, 1, -1), (s, 0, 1), (t, 1, -1))]
    vertices = set()
    for i, (a, h, _) in enumerate(sides):
        for b, g, _ in sides[:i]:
            if a == b:
                continue
            x = Q(h-g, a-b)
            y = h-a*x
            if all(sign*(y+j*x-value) >= 0 for j, value, sign in sides):
                vertices.add((x, y))
    extra = set()
    for x, y in sorted(vertices):
        if any((x*j+y).denominator == 1 and (expected(j)+origin) % 2
               for j in (0, k, *extrema)):
            # Already excluded by the trusted endpoints or a support.
            continue
        d = x.denominator
        # At a vertex, all integral arguments form a single residue class.
        if (d*y).denominator != 1:
            continue
        i = (-int(d*y)*pow(x.numerator, -1, d)) % d
        if i > k:
            continue
        last = i+(k-i)//d*d
        # Along that progression the candidate floor is the integer
        # argument or one less. There can be at most one switch.
        for j in (i, i+d, last, last-d):
            if 0 <= j <= k and (expected(j)+origin) % 2:
                extra.add(j)
                break
    if len(extra) > 2:
        raise ArithmeticError("unexpected number of extra vertices")
    return extra


def certificate(k, rate, phase, base=0, *, total=None, origin=None, guard_even=False):
    """One fixed batch to verify a proposed *mapping* under the floor promise.

    Pass exact rational parameters. Optional side information is trusted.
    origin is the starting source parity, total the full index displacement.
    Return relative parity expectations when origin is unknown, including 0
    so that the measured origin can be subtracted. Otherwise return raw bits.

    Without total, every competing floor rule must also have slope in
    [base, base + 1]. Parity alone cannot enforce that promise. For example,
    floor(i/2) and floor(5*i/2) differ by 2*i and agree at every parity bit.

    guard_even=True also covers a nearest-even *alternative* when total
    and origin are supplied, even with ties at both endpoints.
    The prediction always uses floor.
    """
    if type(k) is not int or k < 1 or type(base) is not int:
        raise ValueError("positive integer last index and integer base required")
    if isinstance(rate, float) or isinstance(phase, float):
        raise TypeError("use exact rational parameters")
    x, y = Q(rate)-base, Q(phase)
    if not (0 <= x <= 1 and 0 <= y < 1):
        raise ValueError("parameters outside the stride or phase interval")
    if origin is not None and origin not in (0, 1):
        raise ValueError("origin must be a bit")
    requested = set()

    def normalized(i):
        requested.add(i)
        return int(y+i*x) & 1

    if total is None:
        _endpoint(k, normalized)
    elif type(total) is not int or total != base*k+int(y+k*x):
        raise ValueError("prediction disagrees with supplied total")
    _, _, _, cert, extrema = _certificate(k, x, y)
    requested.update(cert)
    if guard_even:
        if total is None or origin is None:
            raise ValueError("the tie guard needs a trusted total and initial parity")
        requested.update(_guard(k, x+base, y, origin, extrema))
    if origin is None:
        requested.add(0)
    else:
        requested.discard(0)
    if total is not None:
        requested.discard(k)
    return {i: (int(y+i*x)+base*i+(origin or 0)) & 1 for i in sorted(requested)}


class AmbiguousParity(ValueError):
    """The specified nearest-even mapping has an indistinguishable partner."""


def nearest_certificate(k, rate, offset, *, origin, total):
    """Check a nearest-even proposal against floor OR nearest-even alternatives.

    The ideal real input at i=0 is initial source ID + offset. Thus
    -1/2 <= offset <= 1/2. Only the parity of that source ID is needed.
    Supply the trusted total displacement between the two endpoint IDs.
    The result is a dict of output position to expected raw bit. Raises
    AmbiguousParity when even the entire binary stream is insufficient.
    """
    if type(k) is not int or k < 1 or type(total) is not int or origin not in (0, 1):
        raise ValueError("positive last index, integer total and origin bit required")
    if isinstance(rate, float) or isinstance(offset, float):
        raise TypeError("use exact rational parameters")
    rate, offset, origin = Q(rate), Q(offset), int(origin)

    def raw(i):
        return round(origin+offset+i*rate)

    if raw(0) != origin or raw(k) != origin+total:
        raise ValueError("prediction disagrees with a supplied endpoint")

    a, b = rate.as_integer_ratio()
    y = offset+Q(1, 2)
    if (b*y).denominator == 1:
        first = (-int(b*y)*pow(a, -1, b)) % b
        if first <= k:
            down = (int(y+first*rate)+origin) % 2
            if a % 2 and first+2*b <= k:
                # Three alternating ties pin the exact real line. At a
                # saturated interior chord, parity fixes only the absolute
                # error. One off-progression bit resolves its sign.
                if first == 0 and k % (2*b) == 0:
                    if b == 1:
                        raise AmbiguousParity("opposite endpoint ties give identical bits")
                    indices = (1, b)
                else:
                    indices = (first, first+b, first+2*b)
                return {j: raw(j) % 2 for j in indices if 0 < j < k}
            if a % 2 and first+b <= k:
                # Just two opposite ties. Tilt about their midpoint by
                # less than the separation from every nonintegral wall.
                delta = Q(1-2*down, 4*b*(k+1))
                y += (2*first+b)*delta
                rate -= 2*delta
            elif down:
                y -= Q(1, 2*b)
    return certificate(k, rate, y, rate//1, total=total, origin=origin, guard_even=True)


@dataclass(frozen=True)
class SampleMap:
    """A generator of relative indices with either floor or ties-to-even."""

    last: int
    origin: int
    rate: Q
    offset: Q
    nearest: bool
    positions: tuple[int, ...]
    rounds: int

    def source(self, i):
        if not isinstance(i, int) or not 0 <= i <= self.last:
            raise ValueError("index outside the observation window")
        real = self.rate*i+self.offset
        if self.nearest:
            return round(self.origin+real)-self.origin
        return real//1


def recover_mixed(k, read, *, total, origin=None):
    """Learn a floor or nearest-even mapping with a trusted endpoint advance.

    No rate band or rounding rule needed. The returned generator need only
    match this segment. With two indistinguishable maps, raise AmbiguousParity.
    No guarantee under jitter or other models, even when a result is returned.
    """
    if type(k) is not int or k < 1 or type(total) is not int:
        raise ValueError("positive last index and integer total required")
    if origin is not None and origin not in (0, 1):
        raise ValueError("origin must be a bit")
    seen = {}

    def bit(i):
        if i not in seen:
            value = read(i)
            if value not in (0, 1):
                raise ValueError("expected a bit")
            seen[i] = int(value)
        return seen[i]

    origin = bit(0) if origin is None else int(origin)

    def finish(rate, offset, nearest=False, rounds=0):
        ans = SampleMap(k, origin, Q(rate), Q(offset), nearest, tuple(seen), rounds)
        if (ans.source(0) != 0 or ans.source(k) != total or
                any((ans.source(i)+origin) % 2 != val for i, val in seen.items())):
            raise ValueError("measurements contradict the sampling model")
        return ans

    # Only integer points of the endpoint chord can have a two-way lift.
    # If an error is saturated, both endpoints have the same rounding
    # error, the true slope is total/k, and the first such point detects it.
    chord = Q(total, k)
    a, b = chord.as_integer_ratio()
    if b < k and origin == 0 and a % 2 and (k//b) % 2 == 0 and bit(b) != a % 2:
        if b == 1:
            raise AmbiguousParity("opposite endpoint ties give identical bits")
        return finish(chord, Q(1 if bit(1) != a//b % 2 else -1, 2), True)
    if b == 1:
        return finish(chord, 0)
    base = total//k
    last = total-base*k
    cell = [(Q(x), Q(y)) for x, y in ((0, 0), (1, 0), (1, 1), (0, 1))]

    def constrain(poly, i, value):
        return _clip(_clip(poly, i, value, 1, closed=True), i, value+1, -1, closed=True)

    cell = constrain(cell, k, last)
    for iteration in range(1, 6*k.bit_length()+4):
        a, b, h, cert, edges = _certificate(k, *_centroid(cell))
        rate, y = base+Q(a, b), Q(h, b)
        requested = (*cert, *sorted(_guard(k, rate, y, origin, edges)))
        for i in requested:
            if i == 0 or i == k:
                continue
            low = i*last//k
            z = low+((low+origin+i*base+bit(i)) % 2)
            if z != (i*a+h)//b:
                cell = constrain(cell, i, z)
                if len(cell) == 1:
                    x, v = cell[0]
                    return finish(base+x, v-Q(1, 2), True, iteration)
                if len(cell) < 3:
                    raise ValueError("inconsistent samples")
                break
        else:
            return finish(rate, y, rounds=iteration)
    raise ValueError("inconsistent measurements")
