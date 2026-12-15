# Exact Structure, Bounded Gaps, and Densities of OEIS A325442 (Lean 4)

A zero-dependency **pure Lean 4** formalization, companion **LaTeX paper**, and **Python verification script** giving a complete structural analysis of Clark Kimberling's greedy affine-avoidance sequence [OEIS A325442](https://oeis.org/A325442) and its difference sequences [A325532](https://oeis.org/A325532) and [A325533](https://oeis.org/A325533).

## Overview of Results

Let $S = \{a(1) < a(2) < \dots\} \subset \mathbb{Z}_{\ge 1}$ be [OEIS A325442](https://oeis.org/A325442), defined greedily by $a(1) = 1$ and taking each subsequent term $a(n)$ to be the least integer greater than $a(n-1)$ that is neither $2a(m) - 1$ nor $3a(m)$ for any $m < n$.

This repository formalizes and proves:

1. **Exact Closed-Form Membership (`inS_eq_closed`):** A non-recursive criterion deciding $y \in S$ purely from $y \bmod 12$ and the parities of $v_2$ and $v_3$ (including that no odd multiple of $3$ ever enters $S$).
2. **Kimberling's Conjecture for A325532 (`kimberling_A325532_conjecture`):** Every first difference $a(n+1) - a(n)$ belongs to $\{1, 2, 3\}$, and each of $1, 2, 3$ occurs infinitely often (`A325532_eq_{1,2,3}_inf`).
3. **Complement Difference Bound for A325533 (`A325533_in_1234`):** Every first difference of the complement $C = \mathbb{Z}_{\ge 1} \setminus S$ ([A325443](https://oeis.org/A325443)) belongs to $\{1, 2, 3, 4\}$, and each of $1, 2, 3, 4$ occurs infinitely often (`A325533_eq_{1,2,3,4}_inf`).
4. **Exact Natural Densities with Effective $O(\log N)$ Error (`evenCount_density`, `oddCount_density`, `totalCount_density`):**
   - Even terms of $S$: $\frac{3}{8} = 0.375$
   - Odd terms of $S$: $\frac{29}{144} \approx 0.20139$
   - All terms of $S$: $\frac{83}{144} \approx 0.57639$ (so $a(n) = \frac{144}{83}n + O(\log n)$)
5. **Exact Gap Frequencies in A325532 with Effective $O((\log n)^2)$ Error (`A325532_freq_{1,2,3}`):**
   - Difference $1$: $\frac{34}{83} \approx 40.964\%$
   - Difference $2$: $\frac{37}{83} \approx 44.578\%$
   - Difference $3$: $\frac{12}{83} \approx 14.458\%$

## Repository Contents

| File | Description |
| :--- | :--- |
| `A325442_Full.lean` | Self-contained pure Lean 4 proof (zero Mathlib dependencies, zero `sorry`). |
| `kimberling_A325442.tex` | Full arXiv-style LaTeX manuscript matching the formal proof. |
| `verify_A325532.py` | Independent Python 3 sanity-check script verifying terms, lemmas, and frequencies up to $N = 10^6$. |

## How to Verify

### Lean 4 Proof
Because the formalization uses only core Lean 4 (no Mathlib), it can be checked directly with any Lean 4.8+ installation or pasted into [live.lean-lang.org](https://live.lean-lang.org/):

```bash
lean A325442_Full.lean
