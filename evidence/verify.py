"""Independent direct-mex audit of the results in OddPass.lean (Python 3.9+)."""
from hashlib import sha256
from itertools import combinations


def mex(values):
    values = set(values)
    candidate = 0
    while candidate in values:
        candidate += 1
    return candidate


def solve(moves, limit, positive_heap):
    plain, passed = [], []
    for x in range(limit + 1):
        successors = [x - s for s in moves if s <= x]
        plain.append(mex(plain[t] for t in successors))
        options = [passed[t] for t in successors]
        pass_legal = x > 0 if positive_heap else bool(successors)
        if pass_legal:
            options.append(plain[x])
        passed.append(mex(options))
    return plain, passed


def predicted(members, q, live):
    if live:
        return 1 - q % 2
    if q == 0:
        return 0
    if q % 2 == 0:
        return 1
    return 2 if q in members else 0


def palindrome(members, k):
    bits = [2 * j + 1 in members for j in range(k)]
    return bits == bits[::-1]


def audit():
    candidates = tuple(range(3, 20, 2))
    games = cells = rules = 0
    digest = sha256()
    for count in range(len(candidates) + 1):
        for tail in combinations(candidates, count):
            shape = (1,) + tail
            members = set(shape)
            largest = shape[-1]
            symmetric = palindrome(members, (largest + 1) // 2)
            rules += 1
            for a in range(1, 8):
                moves = tuple(a * s for s in shape)
                end = a * (2 * largest + 10)
                for positive_heap in (False, True):
                    g, h = solve(moves, end + moves[-1] + 2 * a, positive_heap)
                    failures = []
                    last_two = -1
                    for x in range(end + 1):
                        q, r = divmod(x, a)
                        live = positive_heap and r != 0
                        omit_bad = mex(h[x - s] for s in moves if s <= x) != h[x]
                        reverse_bad = mex(h[x + s] for s in moves) != h[x]
                        if live:
                            predicted_omit = q == 0
                        else:
                            predicted_omit = q == 1 or (
                                q > 0 and q % 2 == 0 and palindrome(members, q // 2)
                            )
                        observed = (g[x], h[x], omit_bad, reverse_bad)
                        expected = (q % 2, predicted(members, q, live),
                                    predicted_omit, not live and q in members)
                        assert observed == expected, (shape, a, positive_heap, x, observed, expected)
                        assert mex(g[x + s] for s in moves) == g[x]
                        if omit_bad or reverse_bad:
                            failures.append(x)
                        if h[x] == 2:
                            last_two = x
                        cells += 1
                    if positive_heap:
                        last_bad = a * (largest + int(symmetric))
                        expected_last_two = a * largest
                    else:
                        last_bad = a * (largest + int(symmetric)) + a - 1
                        expected_last_two = a * largest + a - 1
                    assert max(failures) == last_bad
                    assert last_two == expected_last_two
                    start = last_two + 1
                    assert all(h[x] == h[x + 2*a] for x in range(start, end+1))
                    assert all(any(h[x] != h[x+p] for x in range(start, start+2*a))
                               for p in range(1, 2*a))
                    digest.update(bytes(g[:end+1]))
                    digest.update(bytes(h[:end+1]))
                    games += 1
    print(f"odd rule sets: {rules}; scaled games including both conventions: {games}")
    print(f"heap/convention instances individually checked: {cells}")
    print(f"SHA-256 of concatenated ordinary/pass tables: {digest.hexdigest()}")
    for moves, x in [((1, 3, 5), 6), ((1, 5, 9), 10)]:
        g, h = solve(moves, x + max(moves), True)
        reduced = [h[x-s] for s in moves]
        print(f"S={moves}, x={x}: g={g[x]}, removal values={reduced}, "
              f"removal mex={mex(reduced)}, actual h={h[x]}")
    print("All assertions passed.")


if __name__ == "__main__":
    audit()
