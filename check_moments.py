"""Independent exact checks of the row moments. Standard Python 3, no packages."""
from fractions import Fraction
from math import comb
from random import Random


def moments(n, p):
    # For each outgoing borrow store the count, first and second raw sums.
    a = [(1, 0, 0), (0, 0, 0)]
    m = n
    while m:
        m, digit = divmod(m, p)
        b = [[0, 0, 0] for _ in range(2)]
        for old, (count, total, square) in enumerate(a):
            ways0 = digit + 1 - old
            for new, ways in enumerate((ways0, p-ways0)):
                b[new][0] += ways*count
                b[new][1] += ways*(total + new*count)
                b[new][2] += ways*(square + new*(2*total+count))
        a = b
    assert a[0][0] == n+1
    return tuple(a[0])


def from_periods(n, p):
    # The incomplete last period matters. See RowLaws/Kernel.lean.
    center = cost = total = square = 0
    m = p
    while m <= n:
        q, r = divmod(n, m)
        u = Fraction(r+1, m)
        e = m*u*(1-u)
        center += 1-u
        total -= e
        square += (e + 2*cost)*(q+1-u)
        cost += e
        m *= p
    N = n+1
    return N, total+N*center, square+2*center*total+N*center**2


def direct(n, p):
    values = []
    for k in range(n+1):
        x = comb(n, k)
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        values.append(v)
    return n+1, sum(values), sum(v*v for v in values)


def run():
    for p in (2, 3, 5, 7, 11):
        for n in range(1, 151):
            assert direct(n, p) == moments(n, p) == from_periods(n, p), (n, p)
    print("Three exact methods agree for 750 rows and primes.")
    rng = Random(171010884)
    print("L    samples   mean centered second moment / L")
    for L, samples in ((50, 256), (200, 256), (1000, 128), (4000, 32)):
        total = 0.0
        for _ in range(samples):
            n = (1 << L) + rng.getrandbits(L)
            N, a, b = moments(n, 2)
            center = L - n.bit_count()
            d = b - 2*center*a + N*center**2
            assert 4*d <= (3*L+10)*N
            total += d/(N*L)
        print(f"{L:4} {samples:7} {total/samples:27.6f}")


if __name__ == "__main__":
    run()
