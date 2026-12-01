"""Certify the ordinary weighted theta error from the BMOR square-root table."""

import argparse
from fractions import Fraction
import hashlib
import json
from math import isqrt
from pathlib import Path


LOWER = 100_000_000
TABLE_END = 100_000_000_000
UPPER = 102_000_000_000
BLOCK = 100_000_000
SCALE = 160_000
MICRO = 1_000_000
WHEEL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
TABLE_HASH = "c28ce054acfeca3392035587c9db06dd9ef3dbe8baea9cc4d49b9de58642a02d"


def ceil_div(x, y):
    return (x + y - 1) // y


def ceil_sqrt(x):
    return isqrt(x - 1) + 1


def log_upper(x):
    # log(x) <= j log(2)/16, where 2^j > x^16.
    return 6932 * (x**16).bit_length()


def cutoff(lo, hi):
    return isqrt(hi // isqrt(isqrt(lo)))


def moduli_table(filename, maximum):
    raw = filename.read_bytes()
    if hashlib.sha256(raw).hexdigest() != TABLE_HASH:
        raise ValueError("BMOR table differs from the cited edition")
    if maximum > 100_000:
        raise ValueError("modulus outside Theorem 1.9")
    theta = {}
    for line in raw.splitlines():
        q, _, btheta, _, _ = line.decode().split()
        q = int(q)
        if q <= maximum:
            # Add a unit in the last published decimal place.
            theta[q] = ceil_div(*(Fraction(btheta) * MICRO).as_integer_ratio()) + 1
    records = []
    for d in range(3, maximum + 1, 2):
        if any(d % (i*i) == 0 for i in range(2, isqrt(d) + 1)):
            continue
        factor, phi = d, d
        for p in range(2, isqrt(d) + 1):
            if factor % p == 0:
                phi = phi // p * (p - 1)
                factor //= p
        if factor > 1:
            phi = phi // factor * (factor - 1)
        wheel = []
        period, allowed = 1, 1
        for p in WHEEL_PRIMES:
            if d % p:
                period *= p
                allowed *= p - 1
                wheel.append((period, allowed))
        records.append((d, log_upper(d), theta[d], phi, wheel))
    return records


def bounded_count(length, wheel):
    # Coprimality to each successive squarefree period restricts a block
    # of consecutive progression indices to a translate of its reduced residues.
    upper = length
    for k, (period, allowed) in enumerate(wheel, 1):
        cycles = ceil_div(length, period) * allowed
        inclusion_exclusion = ceil_div(length * allowed, period) + 2**k
        upper = min(upper, cycles, inclusion_exclusion)
    return upper


def endpoints():
    lo = LOWER
    while lo < TABLE_END:
        hi = min(TABLE_END, lo + lo // 100)
        yield lo, hi
        lo = hi
    while lo < UPPER:
        hi = min(UPPER, lo + BLOCK)
        yield lo, hi
        lo = hi


def certify(table):
    blocks = [(lo, hi, cutoff(lo, hi)) for lo, hi in endpoints()]
    maximum = max(cap for _, _, cap in blocks)
    records = moduli_table(table, maximum)
    prefix = [0] * (maximum + 1)
    for d, log_d, b, _, _ in records:
        prefix[d] = log_d * b
    for d in range(1, len(prefix)):
        prefix[d] += prefix[d - 1]
    windows = []
    direct = []
    for lo, hi, cap in blocks:
        if hi <= TABLE_END:
            ratio = Fraction(prefix[cap], SCALE * MICRO * isqrt(lo))
            direct.append((ratio, lo, hi, cap))
            continue
        total = 0
        for d, log_d, b, phi, wheel in records:
            if d > cap:
                break
            if d <= 10_000:
                # All eligible d here are odd, and x2(d) >= 10^12.
                upper = b * ceil_sqrt(hi) * SCALE
            else:
                length = ceil_div(hi - TABLE_END, d)
                count = bounded_count(length, wheel)
                excess = count * log_upper(hi) - (lo - TABLE_END) * SCALE // phi
                deficit = ceil_div((hi - TABLE_END) * SCALE, phi)
                upper = b * ceil_sqrt(TABLE_END) * SCALE + MICRO * max(excess, deficit)
            total += log_d * upper
        ratio = Fraction(total, MICRO * SCALE**2 * lo)
        windows.append((ratio, lo, hi, cap))
    combined = direct + windows
    if any(1600 * r > 319 for r, *_ in combined):
        raise ValueError("a window exceeds the target")

    def result(rows):
        ratio, lo, hi, _ = max(rows)
        return dict(windows=len(rows), lower=rows[0][1], upper=rows[-1][2],
                    largest_upper_ratio=str(ratio), worst_lower=lo, worst_upper=hi,
                    maximum_cutoff=max(row[3] for row in rows))
    return dict(table_sha256=TABLE_HASH, square_root_bounds=result(direct),
                beyond_table=result(windows), combined=result(combined))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, help="BMOR b-all-overall.txt")
    parser.add_argument("--verdict", type=Path)
    args = parser.parse_args()
    data = certify(args.table)
    output = json.dumps(data, indent=2) + "\n"
    print(output, end="")
    if args.verdict:
        args.verdict.write_text(output)


if __name__ == "__main__":
    main()
