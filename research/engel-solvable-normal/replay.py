from itertools import product


I = (1, 0, 0, 1)


def multiply(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return ((a * e + b * g) % 3, (a * f + b * h) % 3,
            (c * e + d * g) % 3, (c * f + d * h) % 3)


def inverse(x):
    a, b, c, d = x
    return d, -b % 3, -c % 3, a


def commutator(x, a):
    return multiply(multiply(multiply(inverse(x), inverse(a)), x), a)


def orbit(x, a):
    history = [x]
    while x != I:
        x = commutator(x, a)
        assert x not in history
        history.append(x)
    return history


def generated(generators):
    known = {I}
    frontier = [I]
    for g in frontier:
        for s in generators:
            gs = multiply(g, s)
            if gs not in known:
                known.add(gs)
                frontier.append(gs)
    return known


G = [g for g in product(range(3), repeat=4) if (g[0] * g[3] - g[1] * g[2]) % 3 == 1]
assert len(G) == 24
a = (0, 1, 2, 0)
x = (1, 1, 0, 1)
first = commutator(x, a)
N = generated([multiply(multiply(g, first), inverse(g)) for g in G])
derived = generated([commutator(u, v) for u in N for v in N])
second_derived = generated([commutator(u, v) for u in derived for v in derived])
assert len(N) == 8 and len(derived) == 2 and second_derived == {I}
print(f"Orders of normal closure and its derived series: {len(N)}, {len(derived)}, {len(second_derived)}.")
print(f"Forward orbit from x: {orbit(x, a)}.")
print(f"Inverse orbit from x: {orbit(x, inverse(a))}.")
print(f"Maximum stopping index over all 24 starts: {max(len(orbit(g, a)) - 1 for g in G)}.")
