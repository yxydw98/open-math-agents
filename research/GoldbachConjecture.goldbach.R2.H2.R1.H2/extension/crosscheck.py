"""Recompute every CSV row independently, using an odd sieve and integer array histograms."""

import argparse
import csv
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path

import numpy as np


SCALE = 160_000


def log_index(x):
    return (int(x) ** 16).bit_length() - 1


def ceiling_log(x):
    return 6932 * (1 + log_index(x))


def check_log_two():
    # log(2) = 2 atanh(1/3). The remaining terms decrease at least geometrically.
    low = sum(Fraction(2, (2*j + 1) * 3**(2*j + 1)) for j in range(8))
    tail = Fraction(2, 17 * 3**17) * Fraction(9, 8)
    if not (Fraction(6931, 10000) <= low < low + tail <= Fraction(6932, 10000)):
        raise ValueError("logarithm enclosure failed")


def odd_sieve(top):
    odd = np.ones((top + 1) // 2, dtype=bool)
    odd[0] = False
    for p in range(3, isqrt(top) + 1, 2):
        if odd[p // 2]:
            odd[(p*p) // 2::p] = False
    return np.concatenate(([2], 2 * np.flatnonzero(odd) + 1))


def audit(filename, lower_limit, upper_limit, ordinary=False):
    check_log_two()
    with filename.open() as f:
        reader = csv.reader(f)
        if next(reader, []) != ["lower", "upper", "cutoff", "score", "denominator"]:
            raise ValueError("unexpected certificate header")
        rows = [tuple(map(int, row)) for row in reader]
    if not rows:
        raise ValueError("empty input")
    starts, ends, cutoffs, wanted, denominators = map(list, zip(*rows))
    if (starts[0], ends[-1]) != (lower_limit, upper_limit) or starts[1:] != ends[:-1]:
        raise ValueError("certificate does not cover the requested closed interval")
    if not 4 <= starts[0] < ends[-1] <= (1_000_000_000 if ordinary else 100_000_000):
        raise ValueError("invalid coverage")
    powers_crossed = 0
    for lo, hi, cutoff, _, denominator in rows:
        if hi <= lo or lo % 2 or hi % 2 or denominator != lo*SCALE**2:
            raise ValueError(f"invalid window at {lo}")
        k0, k1 = isqrt(isqrt(lo)), isqrt(isqrt(hi))
        # On each constant fourth-root segment, D(n) increases weakly.
        # Check its actual maximum on even arguments before and after every jump.
        for k in range(k0, k1 + 1):
            last = min(hi, (k + 1)**4 - 1)
            last -= last % 2
            if last >= max(lo, k**4) and isqrt(last // k) > cutoff:
                raise ValueError(f"cutoff misses an even input in [{lo}, {hi}]")
        powers_crossed += k1 - k0
        if cutoff != isqrt(hi // k0):
            raise ValueError(f"unexpected modulus cap at {lo}")

    endpoint_list = np.array([starts[0], *ends], dtype=np.int64) - (0 if ordinary else 2)
    primes = odd_sieve(int(endpoint_list[-1]))
    base = 1 << len(primes).bit_length()
    if len(primes) >= base:
        raise OverflowError("prime count can carry into the logarithm field")
    max_tag = log_index(ends[-1]) * base + 1
    if len(primes) * max_tag >= 2**63:
        raise OverflowError("packed histograms exceed signed 64-bit arithmetic")
    tags = np.fromiter((log_index(p) * base + 1 for p in primes), dtype=np.int64, count=len(primes))
    slots = np.searchsorted(endpoint_list, primes, side="left")
    scores = [0] * len(rows)
    lo_scaled = np.array(starts, dtype=np.int64) * SCALE
    hi_scaled = np.array(ends, dtype=np.int64) * SCALE
    divisor_losses = 0 if ordinary else np.array([ceiling_log(u) for u in ends], dtype=np.int64)
    prime_moduli = primes[primes <= isqrt(max(cutoffs))]
    for d in range(3, max(cutoffs) + 1, 2):
        if any(d % (int(p)**2) == 0 for p in prime_moduli):
            continue
        reduced = [i for i in range(d) if gcd(i, d) == 1]
        phi = len(reduced)
        histogram = np.zeros((len(endpoint_list), d), dtype=np.int64)
        for offset in range(0, len(primes), 1_000_000):
            part = slice(offset, offset + 1_000_000)
            np.add.at(histogram.ravel(), slots[part] * d + primes[part] % d, tags[part])
        np.cumsum(histogram, axis=0, out=histogram)
        selected = histogram[:, reduced]
        lower = 6931 * (selected[:-1] // base)
        upper = 6932 * (selected[1:] // base + selected[1:] % base)
        deficit = (hi_scaled + phi - 1) // phi + divisor_losses - lower.min(axis=1)
        excess = upper.max(axis=1) - lo_scaled // phi
        caps = np.maximum(np.maximum(excess, deficit), 0)
        weight = ceiling_log(d)
        for i, cap in enumerate(caps):
            if d <= cutoffs[i]:
                scores[i] += weight * int(cap)
    for i, score in enumerate(scores):
        over_target = 1600*score > 319*denominators[i] if ordinary else 5*score > denominators[i]
        if score != wanted[i] or over_target:
            raise ValueError(f"row {i} at {starts[i]} fails: computed {score}, stored {wanted[i]}")
    ratios = [Fraction(s, den) for s, den in zip(scores, denominators)]
    worst = max(range(len(rows)), key=ratios.__getitem__)
    print(f"All {len(rows)} scores agree. Checked {len(primes)} primes and {powers_crossed} fourth-power transitions.")
    print(f"Largest upper bound divided by n: {ratios[worst]} on [{starts[worst]}, {ends[worst]}].")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", type=Path)
    parser.add_argument("--lower", type=int, default=1_000_000)
    parser.add_argument("--upper", type=int, default=100_000_000)
    parser.add_argument("--ordinary", action="store_true", help="check the ordinary theta bound with target 319/1600")
    args = parser.parse_args()
    audit(args.csv, args.lower, args.upper, args.ordinary)
