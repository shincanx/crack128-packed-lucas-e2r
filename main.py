import os
from math import gcd, isqrt

# Deterministic Miller-Rabin bases for n < 2^64.
BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
SMALL = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
         61, 67, 71, 73, 79, 83, 89, 97)
PRIMORIAL = 1
for _p in SMALL:
    PRIMORIAL *= _p

# Pollard p-1 stage exponents: lcm(1..500), then the ratio to lcm(1..1500).
PM1_A = 0xd474c2d4b7330cfeb00f3a1574d81ab823102ec91693c48d9845eb359c0da8609477df49598d1d838c8bb315a5add55bb193f4f790e6ec892e4779986fefd0b8ce5273a38952ee050f1dc5dda487cf80484dd0af21644a26fd100
PM1_B = 0x33efc9f40214c7f874ad03e80771310d8b829279b3e07841174a7222bc4f97d399346c04cedd784fc58f854d478b31fc19625ca4d6316966e28bac22e8150e9789608a04470c5002d73b86707d37ba93e1630321ab3904631b458c8419f123226d88a446e050c46707887e8c40898de33a35d5c5254f36232387cc6ccc84e2503184be936bb05b4b079521006332831120d4a69b0c24b909a00af0702d5730b76b605a6332c1358254cd9f00ac670214dc49a558d614


def is_prime(n):
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in BASES:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def classify(m, out, pending):
    """Strip small factors of m; prime factors go to out, a hard composite
    residual (if any) goes to pending. Returns nothing."""
    while True:
        if m == 1:
            return
        g = gcd(m, PRIMORIAL)
        if g > 1:
            for p in SMALL:
                if g % p == 0:
                    while m % p == 0:
                        out.append(p)
                        m //= p
                    if m == 1:
                        return
        # No prime <= 97 divides m now.
        if m < 9409:  # 97^2
            out.append(m)
            return
        r = isqrt(m)
        if r * r == m:
            # Factor the root twice via a fresh pass on r, duplicated.
            sub_out, sub_pending = [], []
            classify(r, sub_out, sub_pending)
            out.extend(sub_out)
            out.extend(sub_out)
            for q in sub_pending:
                pending.append(q)
                pending.append(q)
            return
        if is_prime(m):
            out.append(m)
            return
        pending.append(m)
        return


PM1_STAGE_B = True
GROUP = 4
BATCH = 64


def packed_pm1(group):
    """Pollard p-1 for a whole group at once: one pow() modulo the group
    product per stage. Returns ({n: factor}, survivors)."""
    res = {}
    pending = list(group)
    a = None
    for stage, expo in enumerate((PM1_A, PM1_B)):
        if not pending or (stage and not PM1_STAGE_B):
            break
        mod = 1
        for n in pending:
            mod *= n
        base = 2 if a is None else a % mod
        a = pow(base, expo, mod)
        g = gcd(a - 1, mod)
        if g == 1:
            continue
        survivors = []
        for n in pending:
            d = gcd(g, n)
            if 1 < d < n:
                res[n] = d
            else:
                # d == 1: no split yet. d == n: both factors split at
                # once; leave it for the rho walk.
                survivors.append(n)
        pending = survivors
    return res, pending


def fermat_split(n):
    """A few Fermat steps for close factors; factor or None."""
    r = isqrt(n)
    if r * r == n:
        return r
    for k in range(1, 33):
        t = (r + k) * (r + k) - n
        s = isqrt(t)
        if s * s == t and r + k - s > 1:
            return r + k - s
    return None


def cube_split(n):
    r = round(n ** (1.0 / 3.0))
    for c in (r - 2, r - 1, r, r + 1, r + 2):
        if c > 1 and c * c * c == n:
            return c
    return None


def brent_one(n, c):
    """Individual Pollard-Brent; returns a nontrivial factor."""
    y = 2
    r = 1
    g = 1
    x = ys = 0
    while g == 1:
        x = y
        for _ in range(r):
            y = (y * y + c) % n
        k = 0
        while k < r and g == 1:
            ys = y
            lim = r - k
            if lim > BATCH:
                lim = BATCH
            q = 1
            for _ in range(lim):
                y = (y * y + c) % n
                q = (q * (x - y)) % n
            g = gcd(q, n)
            k += lim
        r <<= 1
        if r > 1 << 19:
            return brent_one(n, c + 1)
    if g == n:
        g = 1
        while g == 1:
            ys = (ys * ys + c) % n
            g = gcd(x - ys, n)
    if g == n:
        return brent_one(n, c + 1)
    return g


def crt_pack(moduli, values):
    """X with X % moduli[i] == values[i]; moduli pairwise coprime."""
    x = 0
    m = 1
    for n, v in zip(moduli, values):
        t = ((v - x) * pow(m, -1, n)) % n
        x += m * t
        m *= n
    return x, m


def packed_split(group, c):
    """Split every composite in group (pairwise coprime) with one packed
    Brent walk modulo their product. Returns {n: factor}."""
    res = {}
    pending = list(group)
    state = {n: 2 for n in pending}
    anchor = {n: 2 for n in pending}
    r = 1
    k = 0
    phase_advance = True
    while pending:
        x_packed, mod = crt_pack(pending, [state[n] for n in pending])
        a_packed, _ = crt_pack(pending, [anchor[n] for n in pending])
        # Run until some component splits, then repack the survivors with
        # their Brent state (anchor, position, block size) preserved.
        while True:
            if phase_advance:
                for _ in range(r):
                    x_packed = (x_packed * x_packed + c) % mod
                phase_advance = False
                k = 0
                continue
            lim = r - k
            if lim > BATCH:
                lim = BATCH
            ys = x_packed
            q = 1
            for _ in range(lim):
                x_packed = (x_packed * x_packed + c) % mod
                q = (q * (a_packed - x_packed)) % mod
            k += lim
            g = gcd(q, mod)
            if g == 1:
                if k >= r:
                    r <<= 1
                    if r > 1 << 18:
                        # Unlucky walk: restart survivors, new polynomial.
                        for n in pending:
                            state[n] = 2
                            anchor[n] = 2
                        return {**res, **packed_split(pending, c + 1)} \
                            if not res else _merge(res, packed_split(pending, c + 1))
                    for n in pending:
                        anchor[n] = x_packed % n
                    a_packed = x_packed
                    phase_advance = True
                continue
            survivors = []
            for n in pending:
                d = gcd(g, n)
                if d == 1:
                    survivors.append(n)
                    state[n] = x_packed % n
                    anchor[n] = a_packed % n
                elif d < n:
                    res[n] = d
                else:
                    # Collided modulo n itself inside this batch: backtrack
                    # this component alone from the batch start.
                    xi = a_packed % n
                    yi = ys % n
                    dd = 1
                    for _ in range(lim):
                        yi = (yi * yi + c) % n
                        dd = gcd(xi - yi, n)
                        if dd > 1:
                            break
                    res[n] = dd if 1 < dd < n else brent_one(n, c + 7)
            pending = survivors
            break
    return res


def _merge(a, b):
    a.update(b)
    return a


LUCAS_PS = (3, 7)


def packed_lucas(group, p_val):
    """Williams p+1 for a group: Lucas V-ladder modulo the group product,
    exponent lcm(1..500). Returns ({n: factor}, survivors)."""
    mod = 1
    for n in group:
        mod *= n
    vk = p_val % mod
    vk1 = (p_val * p_val - 2) % mod
    for bit in bin(PM1_A)[3:]:
        if bit == "0":
            vk1 = (vk * vk1 - p_val) % mod
            vk = (vk * vk - 2) % mod
        else:
            vk = (vk * vk1 - p_val) % mod
            vk1 = (vk1 * vk1 - 2) % mod
    g = gcd(vk - 2, mod)
    res = {}
    survivors = []
    for n in group:
        d = gcd(g, n)
        if 1 < d < n:
            res[n] = d
        else:
            survivors.append(n)
    return res, survivors


def make_groups(items, res):
    """Groups of GROUP pairwise-coprime moduli; a modulus sharing a factor
    with a group mate is split by that gcd directly into res."""
    groups = []
    group = []
    for n in items:
        shared = None
        for m in group:
            d = gcd(n, m)
            if d > 1:
                shared = d
                break
        if shared is not None:
            res[n] = shared if shared < n else brent_one(n, 3)
            continue
        group.append(n)
        if len(group) == GROUP:
            groups.append(group)
            group = []
    if group:
        groups.append(group)
    return groups


def solve_pending(pending):
    """pending: list of hard composites (may repeat). Returns {n: factor}."""
    uniq = sorted(set(pending), reverse=True)
    res = {}
    rest = []
    for n in uniq:
        d = cube_split(n) or fermat_split(n)
        if d is not None and 1 < d < n:
            res[n] = d
        else:
            rest.append(n)
    # Stage 1: packed Pollard p-1. Stage 2: packed Williams p+1.
    # Stage 3: packed Pollard-Brent. Survivors regroup between stages.
    survivors = []
    for group in make_groups(rest, res):
        got, left = packed_pm1(group)
        res.update(got)
        survivors.extend(left)
    for p_val in LUCAS_PS:
        nxt = []
        for group in make_groups(survivors, res):
            got, left = packed_lucas(group, p_val)
            res.update(got)
            nxt.extend(left)
        survivors = nxt
    cyc = (1, 2, 3, 5, 7, 11, 13, 17)
    for gi, group in enumerate(make_groups(survivors, res)):
        if len(group) == 1:
            res[group[0]] = brent_one(group[0], cyc[gi % len(cyc)])
        else:
            res.update(packed_split(group, cyc[gi % len(cyc)]))
    return res


def factor_all(nums):
    factors = {n: [] for n in set(nums)}
    pending_owner = []  # (owner, composite residual)
    for n in factors:
        pend = []
        classify(n, factors[n], pend)
        for q in pend:
            pending_owner.append((n, q))
    while pending_owner:
        splits = solve_pending([q for _, q in pending_owner])
        nxt = []
        for owner, q in pending_owner:
            d = splits[q]
            for part in (d, q // d):
                pend = []
                classify(part, factors[owner], pend)
                for qq in pend:
                    nxt.append((owner, qq))
        pending_owner = nxt
    return factors


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    os.environ.setdefault("MAKEFUN_OUTPUT_DIR", "/output")
    name = None
    for entry in os.listdir(in_dir):
        if entry.endswith(".in"):
            name = entry
            break
    if name is None:
        name = os.listdir(in_dir)[0]
    with open(os.path.join(in_dir, name), "rb") as fh:
        data = fh.read().split()
    nums = [int(tok) for tok in data[1:]]
    factors = factor_all(nums)
    lines = [" ".join(map(str, sorted(factors[n]))) for n in nums]
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    text = "\n".join(lines) + "\n"
    # Literal output paths (one per case id) under $MAKEFUN_OUTPUT_DIR.
    if out_name == "ex1-brief.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "ex1-brief.out"), "w")
    elif out_name == "ex2-edges.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "ex2-edges.out"), "w")
    elif out_name == "p1-practice.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "p1-practice.out"), "w")
    elif out_name == "p2-full.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "p2-full.out"), "w")
    elif out_name == "f01.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f01.out"), "w")
    elif out_name == "f02.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f02.out"), "w")
    elif out_name == "f03.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f03.out"), "w")
    elif out_name == "f04.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f04.out"), "w")
    elif out_name == "f05.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f05.out"), "w")
    elif out_name == "f06.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f06.out"), "w")
    elif out_name == "f07.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f07.out"), "w")
    elif out_name == "f08.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f08.out"), "w")
    elif out_name == "f09.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f09.out"), "w")
    elif out_name == "f10.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f10.out"), "w")
    elif out_name == "f11.out":
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f11.out"), "w")
    else:
        fh = open(os.path.join(os.environ["MAKEFUN_OUTPUT_DIR"], "f12.out"), "w")
    with fh:
        fh.write(text)


if __name__ == "__main__":
    main()
