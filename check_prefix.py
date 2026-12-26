"""Sanity checks for digit cancellation and the prefix mixture. No packages."""
from itertools import product
from math import comb


def step(digits, word, state):
    count = 0
    for d, e in zip(digits, word):
        state = int(e + state > d)
        count += state
    return state, count


def reset(p, digit):
    return int(digit == 0)*(p-1)


def check_word(p, digits):
    a, d, e, f = digits
    if a == d and d in (0, p-1):
        return False
    first = (0 if d == 0 else
             p-1 if d == p-1 else reset(p, a))
    switch = d - int(first > a)
    assert first != a and 0 <= switch < p-1
    for state, copy in product(range(2), range(2)):
        suffix = (e if copy else reset(p, e), reset(p, f))
        w0 = (first, switch) + suffix
        w1 = (first, switch+1) + suffix
        z0, m0 = step(digits, w0, state)
        z1, m1 = step(digits, w1, state)
        assert z0 == z1 and m1-m0 == 1+copy
        assert sum((b-a)*p**i for i, (a, b) in enumerate(zip(w0, w1))) == p
    return True


def check_prefix(n, p, h):
    q = p
    small = []
    cuts = []
    while q <= n:
        r = n % q + 1
        if q <= h:
            small.append((q, r))
        elif r < h:
            cuts.append(r)
        q *= p
    assert len(set(cuts)) <= 1
    for k in range(h):
        x = comb(n, k)
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        predicted = sum(k % q >= r for q, r in small)
        if cuts and k >= cuts[0]:
            predicted += len(cuts)
        assert predicted == v, (n, p, h, k)
    return len(cuts) >= 2


if __name__ == "__main__":
    for p in (2, 3, 5, 7, 11):
        words = sum(check_word(p, d) for d in product(range(p), repeat=4))
        assert words == (p*p-2)*p*p
        prefixes = sum(check_prefix(n, p, h)
                       for n in range(1, 81) for h in range(1, n+2))
        print(f"p={p:2}, four-digit blocks={words:5}, prefixes with jump >= 2: {prefixes}")
        # A long jump within an interval of length two.
        assert check_prefix(p**7, p, 2)
