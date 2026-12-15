#!/usr/bin/env python3
"""
Independent computational verification of the proof of Clark Kimberling's
conjecture for OEIS A325532 (first differences of OEIS A325442).

Numba-accelerated version. Usage: python verify_a325532_fast.py [LIMIT]
"""

import sys
import time

import numpy as np
from numba import njit, prange

LIMIT = 1000000

# Published initial terms from OEIS A325442 and A325532
OEIS_A325442_PREFIX = [
    1, 2, 4, 5, 8, 10, 11, 13, 14, 16, 17, 18, 20, 22, 23,
    26, 28, 29, 32, 34, 36, 37, 38, 40, 41
]
OEIS_A325532_PREFIX = [
    1, 2, 1, 3, 2, 1, 2, 1, 2, 1, 1, 2, 2, 1, 3,
    2, 1, 3, 2, 2, 1, 1, 2, 1, 3
]


@njit(cache=True)
def generate_forward_greedy(limit):
    """Generate A325442 via the literal forward greedy exclusion rule."""
    excluded = np.zeros(limit + 1, np.bool_)
    in_S = np.zeros(limit + 1, np.uint8)
    max_double = (limit + 1) // 2   # 2y - 1 <= limit
    max_triple = limit // 3         # 3y <= limit
    for y in range(1, limit + 1):
        if not excluded[y]:
            in_S[y] = 1
            if 1 < y <= max_double:
                excluded[2 * y - 1] = True
            if y <= max_triple:
                excluded[3 * y] = True
    return in_S


@njit(parallel=True, cache=True)
def generate_backward_preimage(limit):
    """
    Generate A325442 via Proposition 0 (backward preimage criterion).

    For y in [lo, 2*lo - 1), both preimages (y+1)//2 and y//3 are below lo,
    so each such block can be filled in parallel.
    """
    in_S = np.zeros(limit + 1, np.uint8)
    in_S[1] = 1
    lo = 2
    while lo <= limit:
        hi = min(2 * lo - 1, limit + 1)
        for y in prange(lo, hi):
            q = y // 3
            bad_odd = (y & 1) & in_S[(y + 1) >> 1]
            bad_three = (3 * q == y) & in_S[q]
            in_S[y] = 1 ^ (bad_odd | bad_three)
        lo = hi
    return in_S


# Each check returns the first failing index, or -1 if there is none.

@njit(cache=True)
def check_lemma1(in_S):
    for y in range(2, in_S.size, 2):
        n = y
        expected = 1
        while n % 3 == 0:
            n //= 3
            expected ^= 1
        if in_S[y] != expected:
            return y
    return -1


@njit(cache=True)
def check_lemma2(in_S, max_m):
    for m in range(1, max_m + 1):
        if in_S[2 * m] & in_S[3 * m]:
            return m
    return -1


@njit(cache=True)
def check_corollary(in_S, max_m):
    for m in range(1, max_m + 1):
        if not (in_S[6 * m - 1] | in_S[6 * m]):
            return m
    return -1


@njit(cache=True)
def difference_counts(in_S):
    """Histogram of gaps between consecutive terms (no term list needed)."""
    counts = np.zeros(16, np.int64)  # last bin collects any gap >= 15
    prev = 1
    for y in range(2, in_S.size):
        if in_S[y]:
            counts[min(y - prev, 15)] += 1
            prev = y
    return counts


@njit(cache=True)
def check_witnesses(in_S, step, offset, gap):
    """
    Check that base = step*j + offset and base + gap are consecutive terms.
    Returns (number checked, first failing j or -1).
    """
    j = 0
    while step * j + offset + gap < in_S.size:
        base = step * j + offset
        ok = in_S[base] and in_S[base + gap]
        for k in range(1, gap):
            # Matches the original: for gap 2 and 3 the interior is excluded
            ok = ok and not in_S[base + k]
        if not ok:
            return j, j
        j += 1
    return j, -1


def main() -> None:
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else LIMIT
    start = time.perf_counter()

    print(f"Generating A325442 up to N = {limit:,}...")
    in_S = generate_forward_greedy(limit)
    in_S_back = generate_backward_preimage(limit)

    # 1. Verify Proposition 0
    assert np.array_equal(in_S, in_S_back), "Mismatch between forward and backward definitions!"
    del in_S_back
    print("[PASS] Proposition 0: Forward greedy rule matches backward preimage criterion.")

    # 2 & 3. Cross-check against published OEIS prefixes
    head = np.flatnonzero(in_S[:200])
    assert head[:25].tolist() == OEIS_A325442_PREFIX, "A325442 prefix mismatch!"
    assert np.diff(head)[:25].tolist() == OEIS_A325532_PREFIX, "A325532 prefix mismatch!"
    print("[PASS] OEIS prefix check: First 25 terms of A325442 and A325532 match exactly.")

    # 4. Lemma 1
    bad = check_lemma1(in_S)
    assert bad < 0, f"Lemma 1 failed at y = {bad}"
    print(f"[PASS] Lemma 1: Verified for all {limit // 2:,} even integers up to {limit:,}.")

    # 5. Lemma 2
    max_m = limit // 3
    bad = check_lemma2(in_S, max_m)
    assert bad < 0, f"Lemma 2 failed at m = {bad}"
    print(f"[PASS] Lemma 2: Verified no simultaneous (2m, 3m) in S for all 1 <= m <= {max_m:,}.")

    # 6. Corollary
    max_pair = limit // 6
    bad = check_corollary(in_S, max_pair)
    assert bad < 0, f"Pair (6m-1, 6m) missed at m = {bad}"
    print(f"[PASS] Corollary: Every pair {{6m-1, 6m}} intersects S for 1 <= m <= {max_pair:,}.")

    # 7. Main Theorem
    counts = difference_counts(in_S)
    observed = set(np.flatnonzero(counts).tolist())
    assert observed == {1, 2, 3}, f"Unexpected differences: {observed}"
    num_diffs = int(counts.sum())
    print(f"[PASS] Main Theorem: All {num_diffs:,} differences lie in {{1, 2, 3}}.")

    # 8. Sharpness progressions
    checked = []
    for step, offset, gap in ((36, 10, 1), (12, 2, 2), (72, 5, 3)):
        n, bad = check_witnesses(in_S, step, offset, gap)
        assert bad < 0, f"Diff-{gap} witness failed at j = {bad}"
        checked.append(n)
    print(
        f"[PASS] Sharpness witnesses verified: "
        f"{checked[0]:,} (diff 1), {checked[1]:,} (diff 2), {checked[2]:,} (diff 3)."
    )

    # 9. Summary statistics
    total = num_diffs + 1
    even_in_S = int(np.count_nonzero(in_S[2::2]))
    odd_in_S = total - even_in_S
    print("\n--- Empirical Summary up to N =", f"{limit:,} ---")
    print(f"Total terms in A325442 <= N : {total:,} (density {total / limit:.6f})")
    print(f"  Even terms in S <= N      : {even_in_S:,} (density {even_in_S / limit:.6f}, exact limit 0.375000)")
    print(f"  Odd  terms in S <= N      : {odd_in_S:,} (density {odd_in_S / limit:.6f})")
    print("Difference distribution in A325532:")
    for d in (1, 2, 3):
        c = int(counts[d])
        print(f"  d = {d}: {c:>7,} ({100.0 * c / num_diffs}%)")

    print(f"\nElapsed: {time.perf_counter() - start:.2f} s", file=sys.stderr)


if __name__ == "__main__":
    main()