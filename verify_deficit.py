"""Check the finite lemma for the sharp graph-isomorphism deficit bound.

Run 'python3 verify_deficit.py' with deficit_certificates.json beside this file.
Only the optional --regenerate step uses SciPy. All proof checks use integers.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
import json
from math import lcm
from pathlib import Path

CERTIFICATES = Path(__file__).with_name("deficit_certificates.json")


def edges(k):
    return list(combinations(range(k), 2))


def matrix(k, mask):
    a = [[0] * k for _ in range(k)]
    for bit, (i, j) in enumerate(edges(k)):
        a[i][j] = a[j][i] = (mask >> bit) & 1
    return a


def patterns():
    for k in (4, 5):
        by_degree = defaultdict(list)
        for mask in range(1 << len(edges(k))):
            a = matrix(k, mask)
            by_degree[tuple(map(sum, a))].append((mask, a))
        for group in by_degree.values():
            for (am, a), (bm, b) in combinations(group, 2):
                if any(x == y for x, y in zip(a, b)):
                    continue
                if k == 5:
                    yield "five", f"five/{am}/{bm}", a, b
                    continue
                # Opposite vertices of the disagreement four-cycle.
                j, = (j for j in range(1, 4) if a[0][j] == b[0][j])
                for w in range(16):
                    bits = [(w >> i) & 1 for i in range(4)]
                    if bits[0] == bits[j]:
                        continue
                    def attach(h):
                        return [row + [v] for row, v in zip(h, bits)] + [bits + [0]]
                    yield "four+witness", f"four/{am}/{bm}/{w}", attach(a), attach(b)
    for mask in range(128):
        a, b = matrix(6, 0), matrix(6, 0)
        common = [(0, 1)] + list(combinations(range(2, 6), 2))
        for bit, (i, j) in enumerate(common):
            a[i][j] = a[j][i] = b[i][j] = b[j][i] = (mask >> bit) & 1
        for j in range(2, 6):
            i = int(j >= 4)
            a[i][j] = a[j][i] = b[1-i][j] = b[j][1-i] = 1
        yield "two-centers", f"centers/{mask}", a, b


def inequalities(a, b):
    """Return M, h, c for Mz <= h, z >= 0, objective k + c*z."""
    k = len(a)
    size = k*k + 1
    rows, bounds = [], []

    def add(row, bound):
        rows.append(row)
        bounds.append(bound)

    for i in range(k):
        row, col = [0]*size, [0]*size
        for j in range(k):
            row[i*k+j] = col[j*k+i] = 1
        add(row, 1)
        add(col, 1)
    add([-1]*size, -k)  # t >= k - sum(Y)
    for i in range(k):
        for j in range(k):
            diff = [0]*size
            for s in range(k):
                diff[s*k+j] += a[i][s]
                diff[i*k+s] -= b[s][j]
            pos, neg = diff.copy(), [-v for v in diff]
            for s in range(k):
                pos[i*k+s] += 1
                neg[s*k+j] += 1
            add(pos, 1)
            add(neg, 1)
    for i, j in edges(k):
        swap = [0]*size
        swap[i*k+j] = swap[j*k+i] = 1
        swap[i*k+i] = swap[j*k+j] = -1
        add(swap, 0)
    c = [0]*size
    for i in range(k):
        c[i*k+i] = -1
    c[-1] = 1
    return rows, bounds, c


def discover(rows, bounds, c):
    from scipy.optimize import linprog
    result = linprog(c, A_ub=rows, b_ub=bounds, bounds=(0, None))
    if not result.success:
        raise RuntimeError(result.message)
    dual = [Fraction(float(x)).limit_denominator(10000)
            for x in result.ineqlin.marginals]
    den = lcm(*(x.denominator for x in dual))
    return [den, [[i, int(den*x)] for i, x in enumerate(dual) if x]]


def verify(k, rows, bounds, c, certificate):
    den, entries = certificate
    if type(den) is not int or den <= 0:
        raise ValueError("invalid denominator")
    coefficients = [0]*len(c)
    constant = k*den
    for i, v in entries:
        if type(i) is not int or not 0 <= i < len(rows) or type(v) is not int or v > 0:
            raise ValueError("invalid dual multiplier")
        constant += v*bounds[i]
        for j, x in enumerate(rows[i]):
            coefficients[j] += v*x
    if any(left > den*right for left, right in zip(coefficients, c)):
        raise ValueError("invalid dual inequality")
    if constant < 3*den:
        raise ValueError("dual bound below three")
    return Fraction(constant, den)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true")
    args = parser.parse_args()
    certificates = {} if args.regenerate else json.loads(CERTIFICATES.read_text())
    seen, counts, minima = set(), Counter(), {}
    for kind, key, a, b in patterns():
        rows, bounds, c = inequalities(a, b)
        if args.regenerate:
            certificates[key] = discover(rows, bounds, c)
        value = verify(len(a), rows, bounds, c, certificates[key])
        seen.add(key)
        counts[kind] += 1
        minima[kind] = min(value, minima.get(kind, value))
    if set(certificates) != seen or counts != {"four+witness": 96, "five": 246, "two-centers": 128}:
        raise ValueError("pattern coverage mismatch")
    if args.regenerate:
        CERTIFICATES.write_text(json.dumps(certificates, separators=(",", ":")) + "\n")
    for kind, count in counts.items():
        print(f"{kind}: {count} certificates, minimum bound {minima[kind]}")

if __name__ == "__main__":
    main()
