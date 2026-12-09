#!/usr/bin/env python3
"""Find a slope-cover certificate for `LatticeSight.coverOK` by a greedy search.

    python3 examples/find_cover.py CN CD N [--orchard all|gauss|primenorm] [--maxden Q]

Trees are closed disks of squared radius c = CN/CD at lattice points (a, b) of the octant 0 <= b <= a, and
the disk at (a, b) meets the line y = t x exactly when (a t - b)^2 <= c (1 + t^2). The script looks for trees
of the chosen orchard, of norm a^2 + b^2 <= N, that together block every slope t in [0, 1]. Starting from the
slope 0 it repeatedly takes, among the trees that block the current slope, the one that reaches farthest, and
ends its piece at the largest fraction p/q (q <= Q) that the tree still blocks.

It prints the certificate as Lean code. Nothing printed here is trusted: Lean's kernel checks the
certificate with `decide`, and `LatticeSight.coverOK_sound` turns the check into a proof. The orchards are
the predicates used in examples/WorkedExamples.lean (`all`, `primenorm`) and `LatticeSight.GaussTree`
(`gauss`). Standard library only.
"""
import argparse
import math
import sys
from fractions import Fraction


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


ORCHARDS = {
    # every nonzero lattice point (Polya's orchard), in octant coordinates
    "all": lambda a, b: b <= a and a > 0,
    # LatticeSight.GaussTree: Gaussian primes in the octant
    "gauss": lambda a, b: b <= a and (is_prime(a * a + b * b) or (b == 0 and is_prime(a) and a % 4 == 3)),
    # lattice points of prime norm a^2 + b^2
    "primenorm": lambda a, b: b <= a and is_prime(a * a + b * b),
}


def blocks(a, b, c, t):
    """The closed disk of squared radius c at (a, b) meets the line of slope t."""
    return (a * t - b) ** 2 <= c * (1 + t * t)


def last_blocked(a, b, c, s, maxden):
    """The largest fraction p/q in [s, 1] with q <= maxden that the tree (a, b) blocks, given that it blocks s.

    For c <= a^2 the blocked slopes form an interval (`LatticeSight.piece`), so for each denominator q it is
    enough to find the largest p with p/q blocked."""
    if blocks(a, b, c, Fraction(1)):
        return Fraction(1)
    # right end of the blocked interval: the larger root of (a^2 - c) t^2 - 2 a b t + (b^2 - c) = 0
    top = (a * b + math.sqrt(float(c * (a * a + b * b - c)))) / float(a * a - c)
    best = s
    for q in range(1, maxden + 1):
        p = min(q, math.floor(top * q) + 1)  # a float estimate, corrected by the exact test below
        while p >= 0 and Fraction(p, q) > best and not blocks(a, b, c, Fraction(p, q)):
            p -= 1
        if p >= 0 and Fraction(p, q) > best:
            best = Fraction(p, q)
    return best


def find_cover(c, norm, orchard, maxden):
    side = math.isqrt(norm)
    trees = [(a, b) for a in range(side + 1) for b in range(a + 1)
             if a * a + b * b <= norm and orchard(a, b) and c <= a * a]
    pieces, s = [], Fraction(0)
    while True:
        best = None
        for a, b in trees:
            if blocks(a, b, c, s):
                e = last_blocked(a, b, c, s, maxden)
                # the farthest reach wins; among equal reaches, the tree of smallest norm
                if best is None or (e, -(a * a + b * b)) > (best[0], -(best[1] ** 2 + best[2] ** 2)):
                    best = (e, a, b)
        if best is None:
            return pieces, (s, "unblocked")  # no tree of the list blocks the slope s
        if best[0] <= s:
            return pieces, (s, "stuck")  # trees block s, but no breakpoint beyond s is reached
        e, a, b = best
        pieces.append((a, b, e.numerator, e.denominator))
        if e >= 1:
            return pieces, None
        s = e


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("cn", type=int, help="numerator of the squared radius")
    ap.add_argument("cd", type=int, help="denominator of the squared radius")
    ap.add_argument("norm", type=int, help="largest tree norm a^2 + b^2 to use")
    ap.add_argument("--orchard", choices=sorted(ORCHARDS), default="all",
                    help="all: every nonzero lattice point (default); gauss: Gaussian primes; primenorm: prime norm")
    ap.add_argument("--maxden", type=int, default=12, help="largest denominator of a breakpoint (default 12)")
    args = ap.parse_args()
    if args.cn < 0 or args.cd <= 0 or args.norm < 1 or args.maxden < 1:
        ap.error("need CN >= 0, CD > 0, N >= 1 and --maxden >= 1")
    c = Fraction(args.cn, args.cd)
    pieces, stuck = find_cover(c, args.norm, ORCHARDS[args.orchard], args.maxden)
    if stuck is not None:
        s, why = stuck
        if why == "unblocked":
            print(f"no cover found: no {args.orchard} tree of norm <= {args.norm} blocks the slope {s} at squared "
                  f"radius {c}. Try a larger N or a larger radius; or that slope may escape every tree.",
                  file=sys.stderr)
        else:
            print(f"no cover found: stuck at the slope {s}. Trees block it at squared radius {c}, but none reaches "
                  f"a breakpoint beyond it with denominator <= {args.maxden}. Try a larger --maxden, a larger N or "
                  f"a larger radius; or the slopes just above {s} may escape every tree.", file=sys.stderr)
        return 1
    cert = ", ".join(f"⟨{a}, {b}, {p}, {q}⟩" for a, b, p, q in pieces)
    largest = max(a * a + b * b for a, b, _, _ in pieces)
    print(f"-- {len(pieces)} piece{'' if len(pieces) == 1 else 's'}, largest tree norm {largest}")
    print(f"example : LatticeSight.coverOK {args.cn} {args.cd} 0 1")
    print(f"    [{cert}] = true := by")
    print("  decide")
    return 0


if __name__ == "__main__":
    sys.exit(main())
