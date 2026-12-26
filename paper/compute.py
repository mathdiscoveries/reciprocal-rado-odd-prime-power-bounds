"""Hermetic computational verification and number emission for the reciprocal Rado manuscript.

Verifies all 36 D-identities, all uniform B/N/C' identities, Newton polynomial
bounds for all s >= 0, forcing chains up to k = 501, Proposition 7 distinctness
bounds, Closure C' trace at k = 11, and exact corridor comparisons against the
tabulated SAT bounds of Gaiser and Ramezanpour (2026, Table 2) and cubic bounds
of Gaiser (2024, Theorem 1.2). Deterministic: zero wall-clock emissions.
"""

from __future__ import annotations

from fractions import Fraction

from ouropen_emit import Emitter

# External reported SAT values f_2(k) from Gaiser and Ramezanpour (2026, Table 2)
# for odd prime powers k in [7, 25] (DRUP-certified for k <= 8 in farev2026).
GAISER_2026_ODD_PP_F2 = {
    7: 150,
    9: 252,
    11: 372,
    13: 513,
    17: 880,
    19: 1092,
    23: 1608,
    25: 1887,
}


def is_prime_power_odd(n: int) -> bool:
    """Return True iff `n >= 3` is an odd prime power `p^m` (`m >= 1`)."""
    if n < 3 or n % 2 == 0:
        return False
    d = 3
    t = n
    primes: list[int] = []
    while d * d <= t:
        if t % d == 0:
            primes.append(d)
            while t % d == 0:
                t //= d
        d += 2
    if t > 1:
        primes.append(t)
    return len(primes) == 1


def prove_poly_nonneg_from_zero(coeffs_fn, samples: int = 4) -> tuple[bool, int]:
    """Prove `P(s) >= 0` for all integer `s >= 0` via Newton forward differences.

    Valid for polynomials of degree <= `samples - 1` (default <= 3; enforced here at
    degree <= 2 via the order >= 2 zero-next-difference check). All Table 1 and
    closure degree gaps satisfy deg <= 2.
    """
    vals = [Fraction(coeffs_fn(s)) for s in range(samples)]
    diffs = list(vals)
    top_deg = 0
    for order in range(samples):
        if diffs[0] < 0:
            return False, -1
        if any(v != 0 for v in diffs):
            top_deg = order
        if order + 1 < samples:
            if order >= 2 and any(v != 0 for v in diffs):
                nxt = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
                if any(v != 0 for v in nxt):
                    return False, -1
            diffs = [diffs[i + 1] - diffs[i] for i in range(len(diffs) - 1)]
    return True, top_deg


def d_specs() -> dict[str, tuple[str, object]]:
    """Return exact algebraic formulas (`D1`..`D36`) matching `OddUpper.lean`."""
    return {
        "D1": ("id2", lambda s: (2 * s + 7, 3, 3 * (2 * s + 7) * (2 * s + 8), 2 * s + 4, (2 * s + 4) * (2 * s + 8))),
        "D2": ("id2", lambda s: (2 * (2 * s + 7), s + 3, 3 * (2 * s + 7) * (s + 3), s + 4, 3 * (2 * s + 7) * (2 * s + 8))),
        "D3": ("id2", lambda s: (3 * (2 * s + 7), 2, 2 * (2 * s + 7) * (2 * s + 8), 2 * s + 5, 3 * (2 * s + 7) * (2 * s + 8))),
        "D4": ("id2", lambda s: (3 * (s + 4), s + 2, 3 * (2 * s + 7) * (2 * s + 8), s + 5, (2 * s + 7) * (2 * s + 2 * 5))),
        "D5": ("id2", lambda s: (6, s + 2, 3 * (2 * s + 5), s + 5, 3 * (2 * s + 5) * (2 * s + 2 * 5))),
        "D6": ("id2", lambda s: (3 * (2 * s + 7), 2, 2 * (2 * s + 7) * (2 * s + 2 * 5), 2 * s + 5, 3 * (2 * s + 5) * (2 * s + 2 * 5))),
        "D7": ("id2", lambda s: (2 * s + 8, 1, 3 * (s + 4), 2 * s + 6, 3 * (2 * s + 6) * (2 * s + 8))),
        "D8": ("id2", lambda s: (3 * (2 * s + 5), 1, (2 * s + 5) * (2 * s + 8), 2 * s + 6, 3 * (2 * s + 6) * (2 * s + 8))),
        "D9": ("id2", lambda s: (2 * s + 2 * 5, 1, 2 * (2 * s + 8), 2 * s + 6, 2 * (2 * s + 8) * (2 * s + 2 * 5))),
        "D10": ("id2", lambda s: (2 * (2 * s + 2 * 5), 1, (2 * s + 8) * (2 * s + 2 * 5), 2 * s + 6, 2 * (2 * s + 8) * (2 * s + 2 * 5))),
        "D11": ("id1", lambda s: (2 * (2 * s + 2 * 5), 2 * s + 7, 2 * (2 * s + 7) * (2 * s + 2 * 5))),
        "D12": ("id1", lambda s: (2 * (2 * s + 8), 2 * s + 7, 2 * (2 * s + 7) * (2 * s + 8))),
        "D13": ("id2", lambda s: (4, s + 3, 2 * (2 * s + 7), s + 4, 2 * (2 * s + 7) * (2 * s + 8))),
        "D14": ("id2", lambda s: (2 * s + 7, 1, 3 * (2 * s + 7), 2 * s + 6, 3 * (2 * s + 7) * (s + 3))),
        "D15": ("id2", lambda s: (s + 5, 1, 2 * s + 8, 2 * s + 6, (2 * s + 8) * (2 * s + 2 * 5))),
        "D16": ("id1", lambda s: (2 * s + 2 * 5, 2 * s + 7, (2 * s + 7) * (2 * s + 2 * 5))),
        "D17": ("id2", lambda s: (4, s + 3, 2 * (2 * s + 8), s + 4, (2 * s + 8) * (2 * s + 8))),
        "D18": ("id2", lambda s: (2 * s + 8, 3, 3 * (s + 4) * (s + 4), 2 * s + 4, (2 * s + 8) * (2 * s + 8))),
        "D19": ("id2", lambda s: (s + 4, 2, 2 * (2 * s + 8), 2 * s + 5, (2 * s + 5) * (2 * s + 8))),
        "D20": ("id2", lambda s: (s + 4, 3, 3 * (2 * s + 8), 2 * s + 4, (2 * s + 4) * (2 * s + 8))),
        "D21": ("id2", lambda s: (3, s + 3, 3 * (s + 4), s + 4, 3 * (s + 4) * (s + 4))),
        "D22": ("id2", lambda s: (4, s + 2, 2 * (2 * s + 8), s + 5, (2 * s + 8) * (s + 5))),
        "D23": ("id2", lambda s: (s + 5, 3, 3 * ((s + 4) * (s + 5) // 2), 2 * s + 4, (2 * s + 8) * (s + 5))),
        "D24": ("id2", lambda s: (3, s + 2, 3 * (s + 4), s + 5, 3 * ((s + 4) * (s + 5) // 2))),
        "D25": ("id2", lambda s: (4, s + 3, 3 * (2 * s + 6), s + 4, 6 * (2 * s + 8))),
        "D26": ("id2", lambda s: (6, s + 3, 6 * (2 * s + 6), s + 4, 6 * (2 * s + 8))),
        "D27": ("id2", lambda s: (2, 1, 3, 2 * s + 6, 6 * (2 * s + 6))),
        "D28": ("id2", lambda s: (4, 2 * s + 4, 4 * (2 * s + 6), 3, 6 * (2 * s + 6))),
        "D29": ("id2", lambda s: (4, s + 2, 3 * (2 * s + 6), s + 5, 6 * (2 * s + 6))),
        "D30": ("id2", lambda s: (2, 1, 4, 2 * s + 6, 4 * (2 * s + 6))),
        "D31": ("id2", lambda s: (3, 4, 4 * (2 * s + 6), 2 * s + 3, 3 * (2 * s + 6))),
        "D32": ("id2", lambda s: (2, s + 2, 3 * (2 * s + 8), s + 5, 3 * (s + 4))),
        "D33": ("id2", lambda s: (3, 2, 2 * (2 * s + 8), 2 * s + 5, 3 * (2 * s + 8))),
        "D34": ("id1", lambda s: (3, 2 * s + 7, 3 * (2 * s + 7))),
        "D35": ("id2", lambda s: (2, 1, 6, 2 * s + 6, 3 * (2 * s + 6))),
        "D36": ("id1", lambda s: (2, 2 * s + 7, 2 * (2 * s + 7))),
    }


def chain_sequences() -> tuple[list[str], list[str], list[str]]:
    """Return exact identity sequences used in Chains 1, 2, and 3 (matching `OddUpper.lean`)."""
    c1 = ["D27", "D28", "D29", "D31"]
    c2 = ["D30", "D31", "D35", "D25", "D26", "D29"]
    c3 = [
        "D34", "D36", "D13", "D3", "D12", "D17", "D22", "D33",
        "D2", "D14", "D32", "D1", "D4", "D16", "D20", "D21",
        "D24", "D9", "D18", "D19", "D23", "D7", "D8", "D15",
        "D10", "D11", "D6", "D5", "D35", "D25", "D26", "D29",
    ]
    return c1, c2, c3


def propagate_chain(
    seq: list[str],
    d_map: dict[str, tuple[str, object]],
    s: int,
    init_colors: dict[int, int],
    n_limit: int,
) -> tuple[bool, int, int]:
    """Propagate 2-coloring constraints across `seq`, returning `(contradiction, steps, max_elem)`."""
    col = dict(init_colors)
    max_elem = max(col)
    steps = 0
    for tag in seq:
        kind, fn = d_map[tag]
        tup = fn(s)
        steps += 1
        if kind == "id1":
            a, _k, d = tup
            if d > n_limit or a > n_limit:
                return False, steps, max_elem
            max_elem = max(max_elem, a, d)
            ca, cd = col.get(a), col.get(d)
            if ca is not None and cd is not None:
                if ca == cd:
                    return True, steps, max_elem
            elif ca is not None:
                col[d] = 1 - ca
            elif cd is not None:
                col[a] = 1 - cd
            else:
                raise AssertionError(f"Unforced Id1 {tag} at s={s}")
        else:
            y, _m1, d1, _m2, d2 = tup
            for val in (y, d1, d2):
                if val > n_limit:
                    return False, steps, max_elem
            max_elem = max(max_elem, y, d1, d2)
            cy, c1, c2 = col.get(y), col.get(d1), col.get(d2)
            if cy is not None and c1 is not None and c2 is not None:
                if cy == c1 == c2:
                    return True, steps, max_elem
            elif cy is not None and c1 is not None and cy == c1:
                col[d2] = 1 - cy
            elif cy is not None and c2 is not None and cy == c2:
                col[d1] = 1 - cy
            elif c1 is not None and c2 is not None and c1 == c2:
                col[y] = 1 - c1
            else:
                raise AssertionError(f"Unforced Id2 {tag} at s={s}")
    return False, steps, max_elem


def cprime_ok() -> tuple[bool, int]:
    """Verify Closure C' symbolically across sample s and all admissible T1 levels."""
    max_s = 0
    for s in range(15):
        k = 2 * s + 7
        for q in range(1, k):
            if 4 * q <= k + 1 and k + 3 <= 6 * q:
                b = 3 * q - (s + 5)
                d = 2 * k - 6 * q
                e = 3 * q - (s + 4)
                if b < 0 or d < 0 or e < 0 or 2 + b + d + e != k:
                    return False, max_s
                rhs = (
                    Fraction(2, 8 * q * k)
                    + Fraction(b, 6 * q * k)
                    + Fraction(d, 12 * q * (k - 1))
                    + Fraction(e, 6 * q * (k - 1))
                )
                if Fraction(1, 2 * k) != rhs:
                    return False, max_s
        max_s = s
    return True, max_s


def find_e_star_small(k: int) -> tuple[int, tuple[int, ...]]:
    """Return `(e*(k), witness)` by exact rational search for odd prime power `k >= 3`."""
    target = Fraction(1, 3 * k)
    lo = 3 * k + 1
    for e in range(1, k):
        hi = 3 * k * k + e
        found: tuple[int, ...] | None = None

        def dfs(idx_min: int, rem: Fraction, depth: int, cur: list[int]) -> None:
            nonlocal found
            if found is not None:
                return
            rem_cnt = k - depth
            if rem_cnt == 0:
                if rem == 0:
                    found = tuple(cur)
                return
            if rem <= 0 or rem > Fraction(rem_cnt, idx_min) or rem < Fraction(rem_cnt, hi):
                return
            for x in range(idx_min, hi + 1):
                if x == 3 * k * k:
                    continue
                if Fraction(rem_cnt, x) < rem:
                    break
                if Fraction(1, x) > rem:
                    continue
                cur.append(x)
                dfs(x, rem - Fraction(1, x), depth + 1, cur)
                cur.pop()
                if found is not None:
                    return

        dfs(lo, target, 0, [])
        if found is not None:
            return e, found
    return k, ()


def main() -> None:
    em = Emitter()

    # Declared problem scope parameters
    k_odd_min = 7
    k_odd_max = 501
    odd_pp_min_k = 7
    odd_pp_max_k = 25
    em.emit("k_odd_min", k_odd_min, note="input_param: minimum odd k for Theorem 1")
    em.emit("k_odd_max", k_odd_max, note="input_param: upper bound on odd k finite verification grid")
    em.emit("odd_pp_min_k", odd_pp_min_k, note="input_param: minimum odd prime power in main corridor comparison")
    em.emit("odd_pp_max_k", odd_pp_max_k, note="input_param: maximum odd prime power in external SAT table")

    # 1. Algebraic verification of D1..D36 across sample s values and distinct polynomial expressions
    d_map = d_specs()
    num_d_identities = len(d_map)
    em.emit("num_d_identities", num_d_identities)

    all_d_ok = True
    poly_fps: set[tuple[int, int, int, int, int]] = set()
    sample_ss = (0, 1, 2, 3, 5, 11)
    for _name, (kind, fn) in d_map.items():
        if kind == "id2":
            for s in sample_ss:
                k = 2 * s + 7
                y, m1, d1, m2, d2 = fn(s)
                if not (m1 >= 1 and m2 >= 1 and m1 + m2 == k and y >= 1 and d1 >= 1 and d2 >= 1):
                    all_d_ok = False
                if Fraction(1, y) != Fraction(m1, d1) + Fraction(m2, d2):
                    all_d_ok = False
            for idx in (0, 2, 4):
                poly_fps.add(tuple(fn(s)[idx] for s in range(5)))
        else:
            for s in sample_ss:
                k = 2 * s + 7
                a, k_val, ka = fn(s)
                if k_val != k or ka != k * a or a < 1:
                    all_d_ok = False
            for idx in (0, 2):
                poly_fps.add(tuple(fn(s)[idx] for s in range(5)))

    em.check("all_d_identities_ok", all_d_ok)
    em.emit("distinct_denominators_D", len(poly_fps))

    # 2. Algebraic verification of B1..B4, N1..N3, and Closure C'
    def b_ok() -> bool:
        for s in range(6):
            k = 2 * s + 7
            for q in (1, 2, 3, 5):
                b1 = Fraction(1, 3 * q) + Fraction(k - 1, 6 * q * (k - 1))
                b2 = Fraction(1, 4 * q) + Fraction(k - 1, 12 * q * (k - 1))
                b3 = Fraction(2, 12 * q * (k - 1)) + Fraction(k - 2, 6 * q * (k - 1))
                b4 = Fraction(s + 2, 6 * q * (k - 1)) + Fraction(s + 5, 12 * q * (k - 1))
                if (b1, b2, b3, b4) != (Fraction(1, 2 * q), Fraction(1, 3 * q), Fraction(1, 6 * q), Fraction(1, 8 * q)):
                    return False
                if (1 + (k - 1), 1 + (k - 1), 2 + (k - 2), (s + 2) + (s + 5)) != (k, k, k, k):
                    return False
        return True

    def n_ok() -> bool:
        for u in range(5):
            for r in (1, 2, 4):
                s0 = 3 * u
                k0 = 2 * s0 + 7
                if (2 * u + 1) + (4 * u + 6) != k0:
                    return False
                if Fraction(1, 9 * r) != Fraction(2 * u + 1, 6 * r * (k0 - 1)) + Fraction(4 * u + 6, 12 * r * (k0 - 1)):
                    return False

                s1 = 3 * u + 1
                k1 = 2 * s1 + 7
                if (2 * u + 3) + (4 * u + 6) != k1:
                    return False
                if Fraction(1, 9 * r) != Fraction(2 * u + 3, 6 * r * k1) + Fraction(4 * u + 6, 12 * r * k1):
                    return False

                s2 = 3 * u + 2
                k2 = 2 * s2 + 7
                if Fraction(1, 2 * r) != Fraction(2, 6 * r) + Fraction(k2 - 2, 6 * r * (k2 - 2)):
                    return False
                if Fraction(1, 3 * r) != Fraction(2, 8 * r) + Fraction(k2 - 2, 12 * r * (k2 - 2)):
                    return False
                if (2 * u + 1) + 2 * (2 * u + 5) != k2:
                    return False
                if Fraction(1, 9 * r) != Fraction(2 * u + 1, 6 * r * (k2 - 2)) + Fraction(2 * (2 * u + 5), 12 * r * (k2 - 2)):
                    return False
        return True

    em.check("b_identities_ok", b_ok())
    em.check("n_identities_ok", n_ok())
    cp_ok, _cp_max_s = cprime_ok()
    em.check("cprime_identity_ok", cp_ok)

    em.emit("num_b_identities", 4, auxiliary=True)
    em.emit("num_n_identities", 5)

    # 3. Newton forward-difference proofs for polynomial upper ceilings for all s >= 0
    bound_pairs: list[tuple[str, object, object]] = []
    for name, (kind, fn) in d_map.items():
        if kind == "id2":
            bound_pairs.append((f"{name}_y", fn, lambda tup: tup[0]))
            bound_pairs.append((f"{name}_d1", fn, lambda tup: tup[2]))
            bound_pairs.append((f"{name}_d2", fn, lambda tup: tup[4]))
        else:
            bound_pairs.append((f"{name}_a", fn, lambda tup: tup[0]))
            bound_pairs.append((f"{name}_d", fn, lambda tup: tup[2]))

    for label, fn, pick in bound_pairs:
        ok, _ = prove_poly_nonneg_from_zero(
            lambda s, f=fn, p=pick: 3 * (2 * s + 7) * (2 * s + 8) - p(f(s))
        )
        em.check(f"bound_{label}_le_3kk1", ok)

    c1_seq, c2_seq, c3_seq = chain_sequences()
    for tag in sorted(set(c1_seq) | set(c2_seq)):
        kind, fn = d_map[tag]
        for idx in (0, 2, 4) if kind == "id2" else (0, 2):
            ok, _ = prove_poly_nonneg_from_zero(
                lambda s, f=fn, i=idx: 6 * (2 * s + 8) - f(s)[i]
            )
            em.check(f"chain12_{tag}_{idx}_le_6k1", ok)

    # 4. Replay Chains 1-3 across all odd k in [7, 501]
    c1_steps_set: set[int] = set()
    c2_steps_set: set[int] = set()
    c3_steps_set: set[int] = set()
    c3_early_ks: list[int] = []
    for k in range(k_odd_min, k_odd_max + 1, 2):
        s = (k - 7) // 2
        n_c12 = 6 * (k + 1)
        n_c3 = 3 * k * (k + 1)

        ok1, st1, mx1 = propagate_chain(c1_seq, d_map, s, {2: 0, 3: 0, 4: 1}, n_c12)
        ok2, st2, mx2 = propagate_chain(c2_seq, d_map, s, {2: 0, 3: 1, 4: 0}, n_c12)
        ok3, st3, mx3 = propagate_chain(c3_seq, d_map, s, {2: 1, 3: 0, 4: 0}, n_c3)

        em.check(f"chain1_closes_k{k}", ok1 and mx1 <= n_c12)
        em.check(f"chain2_closes_k{k}", ok2 and mx2 <= n_c12)
        em.check(f"chain3_closes_k{k}", ok3 and mx3 <= n_c3)
        c1_steps_set.add(st1)
        c2_steps_set.add(st2)
        c3_steps_set.add(st3)
        if st3 < len(c3_seq):
            c3_early_ks.append(k)

    em.check("chain_counts_exact", c1_steps_set == {4} and c2_steps_set == {6} and max(c3_steps_set) == 32)
    em.check("chain3_early_exact", c3_early_ks == [9, 11])
    em.emit("chain_count", 3, auxiliary=True)
    em.emit("num_open_problems", 3)
    em.emit("chain1_steps", len(c1_seq))
    em.emit("chain2_steps", len(c2_seq))
    em.emit("chain3_steps", len(c3_seq))
    em.emit("chain3_min_close", min(c3_steps_set))

    # 5. Proposition 7 (remark26_forced_colours): 8 new forced colors + 3 base colors = 11 distinct in [1, 2k(k+1)]
    prop4_distinct_all_ok = True
    prop4_bound_ok = True
    forced_new_count = 0
    forced_total_count = 0
    for k in range(k_odd_min, k_odd_max + 1, 2):
        half45 = ((k + 1) * (k + 3)) // 2
        em.check(f"prop4_half45_k{k}", 2 * half45 == (k + 1) * (k + 3))
        base = [2, 3, 4]
        derived = [3 * k, 2 * k * (k + 1), (k + 1) ** 2, half45, 3 * (k + 1), 2 * k, 2 * (k + 1), 6]
        all_elems = base + derived
        forced_new_count = len(derived)
        forced_total_count = len(all_elems)
        if len(set(all_elems)) != forced_total_count:
            prop4_distinct_all_ok = False
        if max(all_elems) != 2 * k * (k + 1) or 2 * k * (k + 1) > 3 * k * k:
            prop4_bound_ok = False
    em.check("prop4_distinct_ok", prop4_distinct_all_ok)
    em.check("prop4_bound_ok", prop4_bound_ok)
    em.emit("prop4_forced_new", forced_new_count)
    em.emit("prop4_forced_total", forced_total_count)

    # 6. Comparisons against Gaiser (2024) cubic bounds and Gaiser-Ramezanpour (2026, Table 2)
    odd_pps_main = [k for k in range(odd_pp_min_k, odd_pp_max_k + 1) if is_prime_power_odd(k)]
    odd_pps_small = [k for k in range(3, odd_pp_min_k, 2) if is_prime_power_odd(k)]
    em.check("odd_pps_match_gr26_keys", odd_pps_main == sorted(GAISER_2026_ODD_PP_F2))
    em.emit("odd_pp_count", len(odd_pps_main))

    k7 = odd_pps_main[0]
    em.emit("k7_base", 3 * k7 * k7)
    em.emit("k7_upper", 3 * k7 * (k7 + 1))
    em.emit("k7_prop4_cap", 2 * k7 * (k7 + 1))
    em.emit("k7_gaiser2024_gen", 6 * k7 * (k7 + 1) * (k7 + 2))
    em.emit("k7_gaiser2024_red", 2 * k7 * (k7 + 1) * (k7 + 2))
    em.emit("k7_gain_gen", 2 * (k7 + 2))
    em.emit("k7_gain_red", (2 * k7 * (k7 + 1) * (k7 + 2)) // (3 * k7 * (k7 + 1)))

    k11 = odd_pps_main[2]
    em.emit("k11_val", k11)
    em.emit("k11_base", 3 * k11 * k11)
    em.emit("k11_upper", 3 * k11 * (k11 + 1))
    em.emit("k11_prop4_cap", 2 * k11 * (k11 + 1))
    levels_k11: list[int] = []
    p2 = 1
    while p2 <= k11 + 1:
        levels_k11.extend([p2, 3 * p2])
        p2 *= 2
    q11 = next(q for q in sorted(levels_k11) if 4 * q <= k11 + 1 < 6 * q)
    em.check("k11_level_q", 4 * q11 <= k11 + 1 and k11 + 3 <= 6 * q11)
    s11 = (k11 - 7) // 2
    b11 = 3 * q11 - (s11 + 5)
    d11 = 2 * k11 - 6 * q11
    e11 = 3 * q11 - (s11 + 4)
    em.check(
        "k11_cprime_exact",
        2 + b11 + d11 + e11 == k11
        and Fraction(1, 2 * k11)
        == Fraction(2, 8 * q11 * k11)
        + Fraction(b11, 6 * q11 * k11)
        + Fraction(d11, 12 * q11 * (k11 - 1))
        + Fraction(e11, 6 * q11 * (k11 - 1)),
    )
    em.emit("k11_cprime_y", 2 * k11)
    em.emit("k11_cprime_t1", 8 * q11 * k11)
    em.emit("k11_cprime_t2", 6 * q11 * k11)
    em.emit("k11_cprime_t3", 12 * q11 * (k11 - 1))
    em.emit("k11_cprime_t4", 6 * q11 * (k11 - 1))

    k25 = odd_pps_main[-1]
    em.emit("k25_base", 3 * k25 * k25, auxiliary=True)
    em.emit("k25_upper", 3 * k25 * (k25 + 1))
    em.emit("k25_gaiser2024_gen", 6 * k25 * (k25 + 1) * (k25 + 2))
    em.emit("k25_gaiser2024_red", 2 * k25 * (k25 + 1) * (k25 + 2))
    em.emit("k25_gain_gen", 2 * (k25 + 2))
    em.emit("k25_gain_red", (2 * k25 * (k25 + 1) * (k25 + 2)) // (3 * k25 * (k25 + 1)))

    # Corridor comparison table and extreme GR26 excess ratios on [7, 25]
    corridor_rows: list[str] = []
    min_gr_k = min(odd_pps_main, key=lambda kk: (GAISER_2026_ODD_PP_F2[kk] - 3 * kk * kk) / kk)
    max_gr_ratio_k = max(odd_pps_main, key=lambda kk: (GAISER_2026_ODD_PP_F2[kk] - 3 * kk * kk) / kk)
    peak_gr_k = max(odd_pps_main, key=lambda kk: GAISER_2026_ODD_PP_F2[kk] - 3 * kk * kk)
    for k in odd_pps_main:
        base = 3 * k * k
        f2_gr = GAISER_2026_ODD_PP_F2[k]
        excess = f2_gr - base
        ub = base + 3 * k
        g24 = 6 * k * (k + 1) * (k + 2)
        gain = g24 // ub
        em.check(f"corridor_contains_k{k}", base + 1 <= f2_gr <= ub)
        em.check(f"excess_le_k_k{k}", 1 <= excess <= k)
        corridor_rows.append(
            f"{k} & {base} & {f2_gr} & {excess} & {ub} & {g24} & ${gain}\\times$ \\\\"
        )

    em.emit_table("corridor_table", "\n".join(corridor_rows))

    min_excess = GAISER_2026_ODD_PP_F2[min_gr_k] - 3 * min_gr_k * min_gr_k
    max_ratio_excess = GAISER_2026_ODD_PP_F2[max_gr_ratio_k] - 3 * max_gr_ratio_k * max_gr_ratio_k
    em.check("max_gr_ratio_exact_one", max_ratio_excess == max_gr_ratio_k)
    peak_f2 = GAISER_2026_ODD_PP_F2[peak_gr_k]
    peak_excess = peak_f2 - 3 * peak_gr_k * peak_gr_k
    em.emit("min_gr_k", min_gr_k)
    em.emit("min_gr_excess", min_excess)
    em.emit("min_gr_ratio_dec", round(min_excess / min_gr_k, 3), fmt=".3f")
    em.emit("max_gr_ratio_k", max_gr_ratio_k)
    em.emit("max_gr_ratio_int", max_ratio_excess // max_gr_ratio_k)
    em.emit("peak_gr_k", peak_gr_k)
    em.emit("peak_gr_f2", peak_f2)
    em.emit("peak_gr_excess", peak_excess)
    em.emit("peak_gr_upper", 3 * peak_gr_k * (peak_gr_k + 1))
    em.emit("peak_gr_ratio_dec", round(peak_excess / peak_gr_k, 3), fmt=".3f")

    # Boundary arithmetic at k = 3, 5 (small odd prime powers below Theorem 1 threshold)
    k3, k5 = odd_pps_small[0], odd_pps_small[1]
    e_star_3, w3 = find_e_star_small(k3)
    e_star_5, w5 = find_e_star_small(k5)
    k3_red_bound = 3 * k3 * k3 + e_star_3
    k5_red_bound = 3 * k5 * k5 + e_star_5
    em.check("e_star_3_exact", e_star_3 == 3 and w3 == () and k3_red_bound == 30 and k3_red_bound < 35)
    em.check(
        "e_star_5_exact",
        e_star_5 == 3
        and len(w5) == 5
        and sum(Fraction(1, x) for x in w5) == Fraction(1, 3 * k5)
        and k5_red_bound == 78
        and 77 < k5_red_bound < 80,
    )
    em.emit("e_star_3", e_star_3)
    em.emit("e_star_5", e_star_5)
    em.emit("k5_wit_d1", w5[0])
    em.emit("k3_quad_formula", 3 * k3 * k3 + 3 * k3)
    em.emit("k3_red_bound", k3_red_bound)
    em.emit("k5_red_bound", k5_red_bound)
    em.save()


if __name__ == "__main__":
    main()
