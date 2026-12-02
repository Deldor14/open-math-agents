"""Optimize record counts from interval-rank bounds, using exact integer arithmetic."""

from dataclasses import dataclass
from fractions import Fraction


def cover(base, pieces):
    """Return the largest profile under these caps, and one optimal cover per length."""
    costs = [0]
    choice = [None]
    for n in range(1, len(base)):
        best, take = base[n], None
        for t, c in pieces:
            trial = c + costs[max(0, n-t)]
            if trial < best:
                best, take = trial, t
        costs.append(best)
        choice.append(take)
    return costs, choice


def single_minimum(base, lower, t):
    """Smallest feasible upper cap at t when it is the only additional piece."""
    required = 0
    for n, value in lower.items():
        for q in range(1, (n+t-1)//t + 1):
            residual = value - base[max(0, n-q*t)]
            required = max(required, -((-residual)//q))
    return required


@dataclass(frozen=True)
class Link:
    site: int
    cap: int
    slope: Fraction
    previous: object


def best_chain(window, slopes, thresholds):
    """Maximal length under the individual cost tests and the record slope recursion."""
    states = [None]  # The empty chain has no previous slope constraint.
    for t, base_slope, threshold in zip(window, slopes, thresholds):
        for length in range(len(states)-1, -1, -1):
            previous = states[length]
            slope = base_slope if previous is None else min(base_slope, previous.slope)
            cap = (t*slope.numerator)//slope.denominator
            if cap < threshold:
                continue
            resulting = Fraction(cap, t)
            if length+1 == len(states):
                states.append(Link(t, cap, resulting, previous))
            elif states[length+1].slope < resulting:
                states[length+1] = Link(t, cap, resulting, previous)
    selected = []
    node = states[-1]
    while node is not None:
        selected.append((node.site, node.cap))
        node = node.previous
    return selected[::-1]


def maximum_contacts(base, lower, window):
    """Return the exact optimum, a realizing profile, and the number of failed mixed covers.

    The baseline is a monotone subadditive nonnegative integer profile on
    0,...,N with base[0]=0. Lower bounds must be consistent with the baseline.
    Record ties count. A nonzero lower bound excludes the identically zero profile.
    """
    N = len(base)-1
    window = sorted(set(window))
    if not base or base[0] != 0 or any(t < 1 or t > N for t in window):
        raise ValueError("invalid horizon or record window")
    if any(n < 0 or n > N or value < 0 or value > base[n] for n, value in lower.items()):
        raise ValueError("invalid or infeasible lower bound")
    slopes = []
    running = None
    sites = set(window)
    for i in range(1, N+1):
        local = Fraction(base[i], i)
        running = local if running is None else min(running, local)
        if i in sites:
            slopes.append(running)
    thresholds = tuple(single_minimum(base, lower, t) for t in window)
    stack = [thresholds]
    seen = set()
    indices = {t: j for j, t in enumerate(window)}
    best, witness, conflicts = 0, list(base), 0
    while stack:
        thresholds = stack.pop()
        if thresholds in seen:
            continue
        seen.add(thresholds)
        selected = best_chain(window, slopes, thresholds)
        if len(selected) <= best:
            continue
        profile, choice = cover(base, selected)
        bad = next((n for n, value in lower.items() if profile[n] < value), None)
        if bad is None:
            best, witness = len(selected), profile
            continue
        conflicts += 1
        caps = dict(selected)
        involved = set()
        while bad > 0 and choice[bad] is not None:
            t = choice[bad]
            involved.add(t)
            bad = max(0, bad-t)
        assert len(involved) >= 2  # Repeated copies of one site passed single_minimum.
        for t in sorted(involved):
            branch = list(thresholds)
            branch[indices[t]] = caps[t]+1
            stack.append(tuple(branch))
    return best, witness, conflicts
