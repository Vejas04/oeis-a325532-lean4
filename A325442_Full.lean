/-
  Complete formalization of OEIS A325442, A325532, and A325533:
  - Equivalence with the forward greedy exclusion rule (inS_iff_greedy)
  - Exact closed-form membership criterion (inS_eq_closed)
  - Kimberling's conjecture A325532(n) ∈ {1, 2, 3} + infinite sharpness
  - Complement difference bound A325533(n) ∈ {1, 2, 3, 4} + infinite sharpness
  - Exact densities: even = 3/8, odd = 29/144, total = 83/144 (with O(log N) error)
  - Exact gap frequencies in A325532: 34/83, 37/83, 12/83 (with O((log n)^2) error)

  Zero external dependencies (pure Lean 4).
-/

namespace A325442_Full

/-! ## Helpers -/

theorem ite_t {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

theorem ite_f {α : Sort u} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

theorem f_ne_t : (false : Bool) ≠ true := by decide
theorem t_ne_f : (true : Bool) ≠ false := by decide

theorem bool_eq_decide_of_iff {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) :
    b = decide P := by
  by_cases hp : P
  · simp [hp, h.mpr hp]
  · cases hb : b
    · simp [hp]
    · exact absurd (h.mp hb) hp

/-! ## Section 1: Sequence Definition & Greedy Equivalence -/

def inS (n : Nat) : Bool :=
  if h0 : n = 0 then false
  else if h1 : n = 1 then true
  else
    let bad2 := if n % 2 = 1 then inS ((n + 1) / 2) else false
    let bad3 := if n % 3 = 0 then inS (n / 3) else false
    !(bad2 || bad3)
termination_by n
decreasing_by all_goals omega

theorem inS_zero : inS 0 = false := by
  rw [inS]
  simp

theorem inS_one : inS 1 = true := by
  rw [inS]
  simp

theorem inS_ge_two {n : Nat} (hn : n ≥ 2) :
    inS n = !((if n % 2 = 1 then inS ((n + 1) / 2) else false) ||
              (if n % 3 = 0 then inS (n / 3) else false)) := by
  rw [inS]
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [h0, h1]

theorem inS_true_iff {n : Nat} (hn : n ≥ 2) :
    inS n = true ↔
      (n % 2 = 1 → inS ((n + 1) / 2) = false) ∧
      (n % 3 = 0 → inS (n / 3) = false) := by
  rw [inS_ge_two hn]
  by_cases hm2 : n % 2 = 1 <;> by_cases hm3 : n % 3 = 0 <;>
    cases h2 : inS ((n + 1) / 2) <;> cases h3 : inS (n / 3) <;>
    simp [hm2, hm3]

theorem inS_iff_greedy {n : Nat} (hn : n ≥ 2) :
    inS n = true ↔ ∀ x, inS x = true → n ≠ 2 * x - 1 ∧ n ≠ 3 * x := by
  rw [inS_true_iff hn]
  constructor
  · rintro ⟨h2, h3⟩ x hx
    constructor
    · intro heq
      have hf := h2 (by omega)
      have hd : (n + 1) / 2 = x := by omega
      rw [hd, hx] at hf
      contradiction
    · intro heq
      have hf := h3 (by omega)
      have hd : n / 3 = x := by omega
      rw [hd, hx] at hf
      contradiction
  · intro hall
    refine ⟨fun hm2 => ?_, fun hm3 => ?_⟩
    · cases h : inS ((n + 1) / 2)
      · rfl
      · exfalso
        have := (hall _ h).1
        omega
    · cases h : inS (n / 3)
      · rfl
      · exfalso
        have := (hall _ h).2
        omega

/-! ## Section 2: 2-adic & 3-adic Valuations and Digit Lengths -/

def v2 (n : Nat) : Nat :=
  if h0 : n = 0 then 0 else if h2 : n % 2 = 0 then 1 + v2 (n / 2) else 0
termination_by n
decreasing_by omega

theorem v2_not_dvd {n : Nat} (h2 : n % 2 ≠ 0) : v2 n = 0 := by
  rw [v2]
  by_cases h0 : n = 0 <;> simp [h0, h2]

theorem v2_dvd {n : Nat} (hn : n > 0) (h2 : n % 2 = 0) : v2 n = 1 + v2 (n / 2) := by
  rw [v2]
  have h0 : n ≠ 0 := by omega
  simp [h0, h2]

theorem v2_mul_two {n : Nat} (hn : n > 0) : v2 (2 * n) = 1 + v2 n := by
  rw [v2_dvd (by omega) (by omega)]
  have hd : (2 * n) / 2 = n := by omega
  rw [hd]

theorem v2_mul_three (n : Nat) : v2 (3 * n) = v2 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rfl
    · by_cases h2 : n % 2 = 0
      · rw [v2_dvd (by omega) (by omega), v2_dvd (by omega) h2]
        have hd : (3 * n) / 2 = 3 * (n / 2) := by omega
        rw [hd, ih (n / 2) (by omega)]
      · rw [v2_not_dvd (by omega), v2_not_dvd h2]

def v3 (n : Nat) : Nat :=
  if h0 : n = 0 then 0 else if h3 : n % 3 = 0 then 1 + v3 (n / 3) else 0
termination_by n
decreasing_by omega

theorem v3_not_dvd {n : Nat} (h3 : n % 3 ≠ 0) : v3 n = 0 := by
  rw [v3]
  by_cases h0 : n = 0 <;> simp [h0, h3]

theorem v3_dvd {n : Nat} (hn : n > 0) (h3 : n % 3 = 0) : v3 n = 1 + v3 (n / 3) := by
  rw [v3]
  have h0 : n ≠ 0 := by omega
  simp [h0, h3]

theorem v3_mul_two (n : Nat) : v3 (2 * n) = v3 n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h0 : n = 0
    · subst h0
      rfl
    · by_cases h3 : n % 3 = 0
      · rw [v3_dvd (by omega) (by omega), v3_dvd (by omega) h3]
        have hd : (2 * n) / 3 = 2 * (n / 3) := by omega
        rw [hd, ih (n / 3) (by omega)]
      · rw [v3_not_dvd (by omega), v3_not_dvd h3]

theorem v3_mul_three {n : Nat} (hn : n > 0) : v3 (3 * n) = 1 + v3 n := by
  rw [v3_dvd (by omega) (by omega)]
  have hd : (3 * n) / 3 = n := by omega
  rw [hd]

theorem v2_mul_six {m : Nat} (hm : m > 0) : v2 (6 * m) = 1 + v2 m := by
  have h : 6 * m = 2 * (3 * m) := by omega
  rw [h, v2_mul_two (by omega), v2_mul_three]

theorem v3_mul_six {m : Nat} (hm : m > 0) : v3 (6 * m) = 1 + v3 m := by
  have h : 6 * m = 2 * (3 * m) := by omega
  rw [h, v3_mul_two, v3_mul_three hm]

def d2 (n : Nat) : Nat :=
  if h0 : n = 0 then 0 else 1 + d2 (n / 2)
termination_by n
decreasing_by omega

theorem d2_zero : d2 0 = 0 := by
  rw [d2]
  simp

theorem d2_pos {n : Nat} (hn : n > 0) : d2 n = 1 + d2 (n / 2) := by
  rw [d2]
  have h0 : n ≠ 0 := by omega
  simp [h0]

theorem d2_mono : ∀ {a b : Nat}, a ≤ b → d2 a ≤ d2 b := by
  intro a b
  revert a
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hab
    by_cases ha : a = 0
    · subst ha
      rw [d2_zero]
      exact Nat.zero_le _
    · rw [d2_pos (n := a) (by omega), d2_pos (n := b) (by omega)]
      have := ih (b / 2) (by omega) (a := a / 2) (by omega)
      omega

def d3 (n : Nat) : Nat :=
  if h0 : n = 0 then 0 else 1 + d3 (n / 3)
termination_by n
decreasing_by omega

theorem d3_zero : d3 0 = 0 := by
  rw [d3]
  simp

theorem d3_pos {n : Nat} (hn : n > 0) : d3 n = 1 + d3 (n / 3) := by
  rw [d3]
  have h0 : n ≠ 0 := by omega
  simp [h0]

theorem d3_mono : ∀ {a b : Nat}, a ≤ b → d3 a ≤ d3 b := by
  intro a b
  revert a
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hab
    by_cases ha : a = 0
    · subst ha
      rw [d3_zero]
      exact Nat.zero_le _
    · rw [d3_pos (n := a) (by omega), d3_pos (n := b) (by omega)]
      have := ih (b / 3) (by omega) (a := a / 3) (by omega)
      omega

/-! ## Section 3: Closed-Form Characterization of A325442 -/

theorem lemma1_even (y : Nat) :
    y ≥ 2 → y % 2 = 0 → (inS y = true ↔ v3 y % 2 = 0) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro hy heven
    rw [inS_true_iff hy]
    have hodd : y % 2 = 1 → inS ((y + 1) / 2) = false := fun h => by omega
    by_cases h3 : y % 3 = 0
    · have hih := ih (y / 3) (by omega) (by omega) (by omega)
      rw [v3_dvd (by omega) h3]
      constructor
      · intro ⟨_, hnot⟩
        have hf := hnot h3
        have hv : v3 (y / 3) % 2 ≠ 0 := fun h => by
          rw [hf] at hih
          exact f_ne_t (hih.mpr h)
        omega
      · intro hv
        refine ⟨hodd, fun _ => ?_⟩
        cases h : inS (y / 3)
        · rfl
        · exfalso
          have := hih.mp h
          omega
    · rw [v3_not_dvd h3]
      exact ⟨fun _ => rfl, fun _ => ⟨hodd, fun hc => absurd hc h3⟩⟩

theorem inS_even_not_dvd3 {y : Nat} (hy : y ≥ 2) (he : y % 2 = 0) (h3 : y % 3 ≠ 0) :
    inS y = true :=
  (lemma1_even y hy he).mpr (by simp [v3_not_dvd h3])

theorem theoremA_no_odd_mul_three (y : Nat) : y % 6 = 3 → inS y = false := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    intro hmod6
    cases hy : inS y
    · rfl
    · exfalso
      have hiff := (inS_true_iff (n := y) (by omega)).mp hy
      by_cases h12 : y % 12 = 3
      · have hf := hiff.1 (by omega)
        have ht := inS_even_not_dvd3 (y := (y + 1) / 2) (by omega) (by omega) (by omega)
        rw [ht] at hf
        contradiction
      · let q := y / 12
        let m := q + 1
        have h6q5 : inS (6 * q + 5) = false := by
          have hf := hiff.1 (by omega)
          have hd : (y + 1) / 2 = 6 * q + 5 := by omega
          rwa [hd] at hf
        have h4q3 : inS (4 * q + 3) = false := by
          have hf := hiff.2 (by omega)
          have hd : y / 3 = 4 * q + 3 := by omega
          rwa [hd] at hf
        have h3m : inS (3 * m) = true := by
          cases h : inS (3 * m)
          · exfalso
            have ht : inS (6 * q + 5) = true := by
              rw [inS_true_iff (by omega)]
              refine ⟨fun _ => ?_, fun _ => by omega⟩
              have hd : (6 * q + 5 + 1) / 2 = 3 * m := by omega
              rwa [hd]
            rw [h6q5] at ht
            contradiction
          · rfl
        by_cases hm_odd : m % 2 = 1
        · have hf := ih (3 * m) (by omega) (by omega)
          rw [h3m] at hf
          contradiction
        · have hv3m := (lemma1_even (3 * m) (by omega) (by omega)).mp h3m
          rw [v3_mul_three (by omega)] at hv3m
          have hm_dvd3 : m % 3 = 0 := by
            by_cases h : m % 3 = 0
            · exact h
            · have := v3_not_dvd h
              omega
          have h2m : inS (2 * m) = true := by
            cases h : inS (2 * m)
            · exfalso
              have ht : inS (4 * q + 3) = true := by
                rw [inS_true_iff (by omega)]
                refine ⟨fun _ => ?_, fun _ => by omega⟩
                have hd : (4 * q + 3 + 1) / 2 = 2 * m := by omega
                rwa [hd]
              rw [h4q3] at ht
              contradiction
            · rfl
          have hv2m := (lemma1_even (2 * m) (by omega) (by omega)).mp h2m
          rw [v3_mul_two m] at hv2m
          omega

theorem propB_aux (d : Nat) : d ≥ 1 → d % 3 = 0 → (inS (d + 1) = true ↔ v2 d % 2 = 0) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd hd3
    by_cases he : d % 2 = 0
    · have hih := ih (d / 2) (by omega) (by omega) (by omega)
      rw [inS_true_iff (by omega), v2_dvd (by omega) he]
      have hdiv : (d + 1 + 1) / 2 = d / 2 + 1 := by omega
      constructor
      · intro ⟨h1, _⟩
        have hf := h1 (by omega)
        rw [hdiv] at hf
        have hv : v2 (d / 2) % 2 ≠ 0 := fun h => by
          rw [hf] at hih
          exact f_ne_t (hih.mpr h)
        omega
      · intro hv
        refine ⟨fun _ => ?_, fun _ => by omega⟩
        rw [hdiv]
        cases h : inS (d / 2 + 1)
        · rfl
        · exfalso
          have := hih.mp h
          omega
    · rw [v2_not_dvd he]
      have ht := inS_even_not_dvd3 (y := d + 1) (by omega) (by omega) (by omega)
      simp [ht]

theorem propB_mod6_1 {y : Nat} (hy : y ≥ 7) (hm : y % 6 = 1) :
    inS y = true ↔ v2 (y - 1) % 2 = 0 := by
  have heq : y - 1 + 1 = y := by omega
  have h := propB_aux (y - 1) (by omega) (by omega)
  rwa [heq] at h

theorem propC_mod12_5 {y : Nat} (hm : y % 12 = 5) : inS y = true := by
  rw [inS_true_iff (by omega)]
  exact ⟨fun _ => theoremA_no_odd_mul_three ((y + 1) / 2) (by omega), fun _ => by omega⟩

theorem propC_mod12_11 {y : Nat} (hm : y % 12 = 11) :
    inS y = true ↔ v3 (y + 1) % 2 = 1 := by
  rw [inS_true_iff (by omega)]
  have hhalf := lemma1_even ((y + 1) / 2) (by omega) (by omega)
  have hv : v3 (y + 1) = v3 ((y + 1) / 2) := by
    have h1 := v3_mul_two ((y + 1) / 2)
    have hm2 : 2 * ((y + 1) / 2) = y + 1 := by omega
    rwa [hm2] at h1
  rw [hv]
  constructor
  · intro ⟨h1, _⟩
    have hf := h1 (by omega)
    have hne : v3 ((y + 1) / 2) % 2 ≠ 0 := fun h => by
      rw [hf] at hhalf
      exact f_ne_t (hhalf.mpr h)
    omega
  · intro hv1
    refine ⟨fun _ => ?_, fun _ => by omega⟩
    cases h : inS ((y + 1) / 2)
    · rfl
    · exfalso
      have := hhalf.mp h
      omega

def inSClosed (y : Nat) : Bool :=
  if y = 0 then false
  else if y = 1 then true
  else if y % 6 = 0 then decide (v3 y % 2 = 0)
  else if y % 2 = 0 then true
  else if y % 6 = 1 then decide (v2 (y - 1) % 2 = 0)
  else if y % 6 = 3 then false
  else if y % 12 = 5 then true
  else decide (v3 (y + 1) % 2 = 1)

theorem inS_eq_closed (y : Nat) : inS y = inSClosed y := by
  unfold inSClosed
  by_cases h0 : y = 0
  · subst h0
    simp [inS_zero]
  by_cases h1 : y = 1
  · subst h1
    simp [inS_one]
  simp only [h0, h1, ↓reduceIte]
  by_cases h60 : y % 6 = 0
  · simp only [h60, ↓reduceIte]
    exact bool_eq_decide_of_iff (lemma1_even y (by omega) (by omega))
  simp only [h60, ↓reduceIte]
  by_cases h20 : y % 2 = 0
  · simp only [h20, ↓reduceIte]
    exact inS_even_not_dvd3 (by omega) h20 (by omega)
  simp only [h20, ↓reduceIte]
  by_cases h61 : y % 6 = 1
  · simp only [h61, ↓reduceIte]
    exact bool_eq_decide_of_iff (propB_mod6_1 (by omega) h61)
  simp only [h61, ↓reduceIte]
  by_cases h63 : y % 6 = 3
  · simp only [h63, ↓reduceIte]
    exact theoremA_no_odd_mul_three y h63
  simp only [h63, ↓reduceIte]
  by_cases h125 : y % 12 = 5
  · simp only [h125, ↓reduceIte]
    exact propC_mod12_5 h125
  simp only [h125, ↓reduceIte]
  exact bool_eq_decide_of_iff (propC_mod12_11 (by omega))

/-! ## Section 4: Bounded Gaps in A325532 & Direct Sharpness -/

theorem lemma2_no_2m_3m (m : Nat) (hm : m ≥ 1) :
    ¬ (inS (2 * m) = true ∧ inS (3 * m) = true) := by
  rintro ⟨h2m, h3m⟩
  by_cases hodd : m % 2 = 1
  · have hf := theoremA_no_odd_mul_three (3 * m) (by omega)
    rw [h3m] at hf
    contradiction
  · have hv2 := (lemma1_even (2 * m) (by omega) (by omega)).mp h2m
    have hv3 := (lemma1_even (3 * m) (by omega) (by omega)).mp h3m
    rw [v3_mul_two m] at hv2
    rw [v3_mul_three (by omega)] at hv3
    omega

theorem no_three_consecutive_absent (y : Nat) (hy : y ≥ 2) :
    inS y = true ∨ inS (y + 1) = true ∨ inS (y + 2) = true := by
  by_cases h0 : inS y = true
  · exact Or.inl h0
  by_cases h1 : inS (y + 1) = true
  · exact Or.inr (Or.inl h1)
  by_cases h2 : inS (y + 2) = true
  · exact Or.inr (Or.inr h2)
  exfalso
  have hmod6 : y % 6 = 5 := by
    by_cases r0 : y % 6 = 0
    · exact absurd (inS_even_not_dvd3 (by omega) (by omega) (by omega)) h2
    by_cases r1 : y % 6 = 1
    · exact absurd (inS_even_not_dvd3 (by omega) (by omega) (by omega)) h1
    by_cases r2 : y % 6 = 2
    · exact absurd (inS_even_not_dvd3 (by omega) (by omega) (by omega)) h0
    by_cases r3 : y % 6 = 3
    · exact absurd (inS_even_not_dvd3 (by omega) (by omega) (by omega)) h1
    by_cases r4 : y % 6 = 4
    · exact absurd (inS_even_not_dvd3 (by omega) (by omega) (by omega)) h0
    omega
  let m := (y + 1) / 6
  have h3m : inS (3 * m) = true := by
    cases h : inS (3 * m)
    · exfalso
      apply h0
      rw [inS_true_iff hy]
      refine ⟨fun _ => ?_, fun _ => by omega⟩
      have hd : (y + 1) / 2 = 3 * m := by omega
      rwa [hd]
    · rfl
  have h2m : inS (2 * m) = true := by
    cases h : inS (2 * m)
    · exfalso
      apply h1
      rw [inS_true_iff (by omega)]
      refine ⟨fun _ => by omega, fun _ => ?_⟩
      have hd : (y + 1) / 3 = 2 * m := by omega
      rwa [hd]
    · rfl
  exact lemma2_no_2m_3m m (by omega) ⟨h2m, h3m⟩

def nextInS (a : Nat) : Nat :=
  if inS (a + 1) = true then a + 1 else if inS (a + 2) = true then a + 2 else a + 3

theorem nextInS_spec {a : Nat} (ha : a ≥ 1) :
    inS (nextInS a) = true ∧ a < nextInS a ∧ nextInS a ≤ a + 3 ∧
    (∀ z, a < z → z < nextInS a → inS z = false) := by
  unfold nextInS
  cases h1 : inS (a + 1)
  · rw [ite_f f_ne_t]
    cases h2 : inS (a + 2)
    · rw [ite_f f_ne_t]
      have h3 : inS (a + 3) = true := by
        rcases no_three_consecutive_absent (a + 1) (by omega) with c1 | c2 | c3
        · rw [h1] at c1
          contradiction
        · have e : a + 1 + 1 = a + 2 := by omega
          rw [e, h2] at c2
          contradiction
        · have e : a + 1 + 2 = a + 3 := by omega
          rw [e] at c3
          exact c3
      refine ⟨h3, by omega, by omega, fun z hgt hlt => ?_⟩
      by_cases hz : z = a + 1
      · subst hz
        exact h1
      · have hz2 : z = a + 2 := by omega
        subst hz2
        exact h2
    · rw [ite_t (rfl : (true : Bool) = true)]
      refine ⟨h2, by omega, by omega, fun z hgt hlt => ?_⟩
      have hz : z = a + 1 := by omega
      subst hz
      exact h1
  · rw [ite_t (rfl : (true : Bool) = true)]
    exact ⟨h1, by omega, by omega, fun _ _ _ => by omega⟩

def A325442 : Nat → Nat
  | 0 => 1
  | n + 1 => nextInS (A325442 n)

def A325532 (n : Nat) : Nat := A325442 (n + 1) - A325442 n

theorem A325442_inS (n : Nat) : inS (A325442 n) = true ∧ A325442 n ≥ 1 := by
  induction n with
  | zero =>
    simp only [A325442]
    exact ⟨inS_one, Nat.le_refl 1⟩
  | succ n ih =>
    simp only [A325442]
    have hs := nextInS_spec ih.2
    exact ⟨hs.1, by omega⟩

theorem A325442_consecutive (n : Nat) :
    A325442 n < A325442 (n + 1) ∧ A325442 (n + 1) ≤ A325442 n + 3 ∧
    ∀ z, A325442 n < z → z < A325442 (n + 1) → inS z = false := by
  have hs := nextInS_spec (A325442_inS n).2
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩

theorem kimberling_A325532_conjecture (n : Nat) :
    A325532 n = 1 ∨ A325532 n = 2 ∨ A325532 n = 3 := by
  have hc := A325442_consecutive n
  have hb : 1 ≤ A325532 n ∧ A325532 n ≤ 3 := by
    unfold A325532
    omega
  by_cases d1 : A325532 n = 1
  · exact Or.inl d1
  by_cases d2 : A325532 n = 2
  · exact Or.inr (Or.inl d2)
  exact Or.inr (Or.inr (by omega))

theorem A325442_le (n : Nat) : A325442 n ≤ 3 * n + 1 := by
  induction n with
  | zero => simp [A325442]
  | succ n ih =>
    have hc := A325442_consecutive n
    omega

theorem diff_one_inf (j : Nat) : inS (36 * j + 10) = true ∧ inS (36 * j + 11) = true := by
  refine ⟨inS_even_not_dvd3 (by omega) (by omega) (by omega), ?_⟩
  rw [propC_mod12_11 (by omega)]
  have h1 : 36 * j + 11 + 1 = 6 * (6 * j + 2) := by omega
  rw [h1, v3_mul_six (by omega), v3_not_dvd (by omega)]

theorem diff_two_inf (j : Nat) :
    inS (12 * j + 2) = true ∧ inS (12 * j + 3) = false ∧ inS (12 * j + 4) = true :=
  ⟨inS_even_not_dvd3 (by omega) (by omega) (by omega),
   theoremA_no_odd_mul_three (12 * j + 3) (by omega),
   inS_even_not_dvd3 (by omega) (by omega) (by omega)⟩

theorem diff_three_inf (t : Nat) :
    inS (72 * t + 5) = true ∧ inS (72 * t + 6) = false ∧
    inS (72 * t + 7) = false ∧ inS (72 * t + 8) = true := by
  refine ⟨propC_mod12_5 (by omega), ?_, ?_, inS_even_not_dvd3 (by omega) (by omega) (by omega)⟩
  · cases h : inS (72 * t + 6)
    · rfl
    · exfalso
      have hv := (lemma1_even _ (by omega) (by omega)).mp h
      have h1 : 72 * t + 6 = 6 * (12 * t + 1) := by omega
      rw [h1, v3_mul_six (by omega), v3_not_dvd (by omega)] at hv
      omega
  · cases h : inS (72 * t + 7)
    · rfl
    · exfalso
      have hv := (propB_mod6_1 (y := 72 * t + 7) (by omega) (by omega)).mp h
      have h1 : 72 * t + 7 - 1 = 6 * (12 * t + 1) := by omega
      rw [h1, v2_mul_six (by omega), v2_not_dvd (by omega)] at hv
      omega

theorem A325442_bracket (x : Nat) (hx : x ≥ 1) :
    ∃ n, A325442 n ≤ x ∧ x < A325442 (n + 1) := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases hx0 : x = 0
    · subst hx0
      have h0 : A325442 0 = 1 := rfl
      have hc := (A325442_consecutive 0).1
      exact ⟨0, by omega, by omega⟩
    · rcases ih (by omega) with ⟨n, hle, hlt⟩
      by_cases heq : x + 1 = A325442 (n + 1)
      · have hc := (A325442_consecutive (n + 1)).1
        exact ⟨n + 1, by omega, by omega⟩
      · exact ⟨n, by omega, by omega⟩

theorem A325442_surj {x : Nat} (hx : inS x = true) : ∃ n, A325442 n = x := by
  have hx1 : x ≥ 1 := by
    by_cases h0 : x = 0
    · subst h0
      rw [inS_zero] at hx
      exact absurd hx f_ne_t
    · omega
  rcases A325442_bracket x hx1 with ⟨n, hle, hlt⟩
  refine ⟨n, ?_⟩
  by_cases heq : A325442 n = x
  · exact heq
  · exfalso
    have hf := (A325442_consecutive n).2.2 x (by omega) hlt
    rw [hx] at hf
    exact t_ne_f hf

theorem A325532_eq_1_inf (K : Nat) : ∃ n, n ≥ K ∧ A325532 n = 1 := by
  have ⟨h0, h1⟩ := diff_one_inf K
  rcases A325442_surj h0 with ⟨n, hn⟩
  have hle := A325442_le n
  refine ⟨n, by omega, ?_⟩
  change nextInS (A325442 n) - A325442 n = 1
  rw [hn]
  unfold nextInS
  have e1 : 36 * K + 10 + 1 = 36 * K + 11 := by omega
  rw [e1, h1, ite_t (rfl : (true : Bool) = true)]
  omega

theorem A325532_eq_2_inf (K : Nat) : ∃ n, n ≥ K ∧ A325532 n = 2 := by
  have ⟨h0, h1, h2⟩ := diff_two_inf K
  rcases A325442_surj h0 with ⟨n, hn⟩
  have hle := A325442_le n
  refine ⟨n, by omega, ?_⟩
  change nextInS (A325442 n) - A325442 n = 2
  rw [hn]
  unfold nextInS
  have e1 : 12 * K + 2 + 1 = 12 * K + 3 := by omega
  have e2 : 12 * K + 2 + 2 = 12 * K + 4 := by omega
  rw [e1, e2, h1, h2, ite_f f_ne_t, ite_t (rfl : (true : Bool) = true)]
  omega

theorem A325532_eq_3_inf (K : Nat) : ∃ n, n ≥ K ∧ A325532 n = 3 := by
  have ⟨h0, h1, h2, _⟩ := diff_three_inf K
  rcases A325442_surj h0 with ⟨n, hn⟩
  have hle := A325442_le n
  refine ⟨n, by omega, ?_⟩
  change nextInS (A325442 n) - A325442 n = 3
  rw [hn]
  unfold nextInS
  have e1 : 72 * K + 5 + 1 = 72 * K + 6 := by omega
  have e2 : 72 * K + 5 + 2 = 72 * K + 7 := by omega
  rw [e1, e2, h1, h2, ite_f f_ne_t, ite_f f_ne_t]
  omega

/-! ## Section 5: Complement Differences A325533 ∈ {1, 2, 3, 4} & Direct Sharpness -/

theorem not_all_three_around_6m (m : Nat) (hm : m ≥ 1) :
    ¬ (inS (6 * m - 1) = true ∧ inS (6 * m) = true ∧ inS (6 * m + 1) = true) := by
  rintro ⟨h1, h2, h3⟩
  have hv3 := (lemma1_even (6 * m) (by omega) (by omega)).mp h2
  have hv2 := (propB_mod6_1 (y := 6 * m + 1) (by omega) (by omega)).mp h3
  have hs : 6 * m + 1 - 1 = 6 * m := by omega
  rw [hs, v2_mul_six (by omega)] at hv2
  have hm_even : m % 2 = 0 := by
    by_cases h : m % 2 = 0
    · exact h
    · have := v2_not_dvd h
      omega
  have hv3' := (propC_mod12_11 (y := 6 * m - 1) (by omega)).mp h1
  have ha : 6 * m - 1 + 1 = 6 * m := by omega
  rw [ha] at hv3'
  omega

theorem no_four_consecutive_inS (y : Nat) (hy : y ≥ 1) :
    inS y = false ∨ inS (y + 1) = false ∨ inS (y + 2) = false ∨ inS (y + 3) = false := by
  by_cases r0 : y % 6 = 0
  · exact Or.inr (Or.inr (Or.inr (theoremA_no_odd_mul_three _ (by omega))))
  by_cases r1 : y % 6 = 1
  · exact Or.inr (Or.inr (Or.inl (theoremA_no_odd_mul_three _ (by omega))))
  by_cases r2 : y % 6 = 2
  · exact Or.inr (Or.inl (theoremA_no_odd_mul_three _ (by omega)))
  by_cases r3 : y % 6 = 3
  · exact Or.inl (theoremA_no_odd_mul_three _ (by omega))
  by_cases r4 : y % 6 = 4
  · cases h1 : inS (y + 1)
    · exact Or.inr (Or.inl rfl)
    cases h2 : inS (y + 2)
    · exact Or.inr (Or.inr (Or.inl rfl))
    cases h3 : inS (y + 3)
    · exact Or.inr (Or.inr (Or.inr rfl))
    exfalso
    let m := (y + 2) / 6
    have e1 : y + 1 = 6 * m - 1 := by omega
    have e2 : y + 2 = 6 * m := by omega
    have e3 : y + 3 = 6 * m + 1 := by omega
    rw [e1] at h1
    rw [e2] at h2
    rw [e3] at h3
    exact not_all_three_around_6m m (by omega) ⟨h1, h2, h3⟩
  · cases h0 : inS y
    · exact Or.inl rfl
    cases h1 : inS (y + 1)
    · exact Or.inr (Or.inl rfl)
    cases h2 : inS (y + 2)
    · exact Or.inr (Or.inr (Or.inl rfl))
    exfalso
    let m := (y + 1) / 6
    have e0 : y = 6 * m - 1 := by omega
    have e1 : y + 1 = 6 * m := by omega
    have e2 : y + 2 = 6 * m + 1 := by omega
    rw [e0] at h0
    rw [e1] at h1
    rw [e2] at h2
    exact not_all_three_around_6m m (by omega) ⟨h0, h1, h2⟩

def nextOutS (a : Nat) : Nat :=
  if inS (a + 1) = false then a + 1
  else if inS (a + 2) = false then a + 2
  else if inS (a + 3) = false then a + 3
  else a + 4

theorem nextOutS_spec {a : Nat} (ha : a ≥ 1) :
    inS (nextOutS a) = false ∧ a < nextOutS a ∧ nextOutS a ≤ a + 4 ∧
    (∀ z, a < z → z < nextOutS a → inS z = true) := by
  unfold nextOutS
  cases h1 : inS (a + 1)
  · rw [ite_t (rfl : (false : Bool) = false)]
    exact ⟨h1, by omega, by omega, fun _ _ _ => by omega⟩
  · rw [ite_f t_ne_f]
    cases h2 : inS (a + 2)
    · rw [ite_t (rfl : (false : Bool) = false)]
      refine ⟨h2, by omega, by omega, fun z hgt hlt => ?_⟩
      have hz : z = a + 1 := by omega
      subst hz
      exact h1
    · rw [ite_f t_ne_f]
      cases h3 : inS (a + 3)
      · rw [ite_t (rfl : (false : Bool) = false)]
        refine ⟨h3, by omega, by omega, fun z hgt hlt => ?_⟩
        by_cases hz : z = a + 1
        · subst hz
          exact h1
        · have hz2 : z = a + 2 := by omega
          subst hz2
          exact h2
      · rw [ite_f t_ne_f]
        have h4 : inS (a + 4) = false := by
          rcases no_four_consecutive_inS (a + 1) (by omega) with c1 | c2 | c3 | c4
          · rw [h1] at c1
            contradiction
          · have e : a + 1 + 1 = a + 2 := by omega
            rw [e, h2] at c2
            contradiction
          · have e : a + 1 + 2 = a + 3 := by omega
            rw [e, h3] at c3
            contradiction
          · have e : a + 1 + 3 = a + 4 := by omega
            rw [e] at c4
            exact c4
        refine ⟨h4, by omega, by omega, fun z hgt hlt => ?_⟩
        by_cases hz1 : z = a + 1
        · subst hz1
          exact h1
        by_cases hz2 : z = a + 2
        · subst hz2
          exact h2
        have hz3 : z = a + 3 := by omega
        subst hz3
        exact h3

def A325443 : Nat → Nat
  | 0 => 3
  | n + 1 => nextOutS (A325443 n)

def A325533 (n : Nat) : Nat := A325443 (n + 1) - A325443 n

theorem A325443_outS (n : Nat) : inS (A325443 n) = false ∧ A325443 n ≥ 3 := by
  induction n with
  | zero =>
    simp only [A325443]
    exact ⟨theoremA_no_odd_mul_three 3 (by omega), Nat.le_refl 3⟩
  | succ n ih =>
    simp only [A325443]
    have hs := nextOutS_spec (by omega : A325443 n ≥ 1)
    exact ⟨hs.1, by omega⟩

theorem A325443_consecutive (n : Nat) :
    A325443 n < A325443 (n + 1) ∧ A325443 (n + 1) ≤ A325443 n + 4 ∧
    ∀ z, A325443 n < z → z < A325443 (n + 1) → inS z = true := by
  have hge3 := (A325443_outS n).2
  have hs := nextOutS_spec (by omega : A325443 n ≥ 1)
  exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩

theorem A325443_le (n : Nat) : A325443 n ≤ 4 * n + 3 := by
  induction n with
  | zero => simp [A325443]
  | succ n ih =>
    have hc := A325443_consecutive n
    omega

theorem A325533_in_1234 (n : Nat) :
    A325533 n = 1 ∨ A325533 n = 2 ∨ A325533 n = 3 ∨ A325533 n = 4 := by
  have hc := A325443_consecutive n
  have hb : 1 ≤ A325533 n ∧ A325533 n ≤ 4 := by
    unfold A325533
    omega
  by_cases d1 : A325533 n = 1
  · exact Or.inl d1
  by_cases d2 : A325533 n = 2
  · exact Or.inr (Or.inl d2)
  by_cases d3 : A325533 n = 3
  · exact Or.inr (Or.inr (Or.inl d3))
  exact Or.inr (Or.inr (Or.inr (by omega)))

theorem comp_diff_one_inf (t : Nat) : inS (72 * t + 6) = false ∧ inS (72 * t + 7) = false :=
  ⟨(diff_three_inf t).2.1, (diff_three_inf t).2.2.1⟩

theorem comp_diff_two_inf (t : Nat) :
    inS (12 * t + 7) = false ∧ inS (12 * t + 8) = true ∧ inS (12 * t + 9) = false := by
  refine ⟨?_, inS_even_not_dvd3 (by omega) (by omega) (by omega),
          theoremA_no_odd_mul_three _ (by omega)⟩
  cases h : inS (12 * t + 7)
  · rfl
  · exfalso
    have hv := (propB_mod6_1 (y := 12 * t + 7) (by omega) (by omega)).mp h
    have h1 : 12 * t + 7 - 1 = 2 * (6 * t + 3) := by omega
    rw [h1, v2_mul_two (by omega), v2_not_dvd (by omega)] at hv
    omega

theorem comp_diff_three_inf (j : Nat) :
    inS (36 * j + 3) = false ∧ inS (36 * j + 4) = true ∧
    inS (36 * j + 5) = true ∧ inS (36 * j + 6) = false := by
  refine ⟨theoremA_no_odd_mul_three _ (by omega), inS_even_not_dvd3 (by omega) (by omega) (by omega),
          propC_mod12_5 (by omega), ?_⟩
  cases h : inS (36 * j + 6)
  · rfl
  · exfalso
    have hv := (lemma1_even _ (by omega) (by omega)).mp h
    have h1 : 36 * j + 6 = 6 * (6 * j + 1) := by omega
    rw [h1, v3_mul_six (by omega), v3_not_dvd (by omega)] at hv
    omega

theorem comp_diff_four_inf (j : Nat) :
    inS (108 * j + 15) = false ∧ inS (108 * j + 16) = true ∧
    inS (108 * j + 17) = true ∧ inS (108 * j + 18) = true ∧ inS (108 * j + 19) = false := by
  refine ⟨theoremA_no_odd_mul_three _ (by omega), inS_even_not_dvd3 (by omega) (by omega) (by omega),
          propC_mod12_5 (by omega), ?_, ?_⟩
  · rw [lemma1_even _ (by omega) (by omega)]
    have h1 : 108 * j + 18 = 6 * (3 * (6 * j + 1)) := by omega
    rw [h1, v3_mul_six (by omega), v3_mul_three (by omega), v3_not_dvd (by omega)]
  · cases h : inS (108 * j + 19)
    · rfl
    · exfalso
      have hv := (propB_mod6_1 (y := 108 * j + 19) (by omega) (by omega)).mp h
      have h1 : 108 * j + 19 - 1 = 2 * (54 * j + 9) := by omega
      rw [h1, v2_mul_two (by omega), v2_not_dvd (by omega)] at hv
      omega

theorem A325443_bracket (x : Nat) (hx : x ≥ 3) :
    ∃ n, A325443 n ≤ x ∧ x < A325443 (n + 1) := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases hx3 : x < 3
    · have h0 : A325443 0 = 3 := rfl
      have hc := (A325443_consecutive 0).1
      exact ⟨0, by omega, by omega⟩
    · rcases ih (by omega) with ⟨n, hle, hlt⟩
      by_cases heq : x + 1 = A325443 (n + 1)
      · have hc := (A325443_consecutive (n + 1)).1
        exact ⟨n + 1, by omega, by omega⟩
      · exact ⟨n, by omega, by omega⟩

theorem A325443_surj {x : Nat} (hx3 : x ≥ 3) (hx : inS x = false) : ∃ n, A325443 n = x := by
  rcases A325443_bracket x hx3 with ⟨n, hle, hlt⟩
  refine ⟨n, ?_⟩
  by_cases heq : A325443 n = x
  · exact heq
  · exfalso
    have ht := (A325443_consecutive n).2.2 x (by omega) hlt
    rw [hx] at ht
    exact f_ne_t ht

theorem A325533_eq_1_inf (K : Nat) : ∃ n, n ≥ K ∧ A325533 n = 1 := by
  have ⟨h0, h1⟩ := comp_diff_one_inf K
  rcases A325443_surj (by omega) h0 with ⟨n, hn⟩
  have hle := A325443_le n
  refine ⟨n, by omega, ?_⟩
  change nextOutS (A325443 n) - A325443 n = 1
  rw [hn]
  unfold nextOutS
  have e1 : 72 * K + 6 + 1 = 72 * K + 7 := by omega
  rw [e1, h1, ite_t (rfl : (false : Bool) = false)]
  omega

theorem A325533_eq_2_inf (K : Nat) : ∃ n, n ≥ K ∧ A325533 n = 2 := by
  have ⟨h0, h1, h2⟩ := comp_diff_two_inf K
  rcases A325443_surj (by omega) h0 with ⟨n, hn⟩
  have hle := A325443_le n
  refine ⟨n, by omega, ?_⟩
  change nextOutS (A325443 n) - A325443 n = 2
  rw [hn]
  unfold nextOutS
  have e1 : 12 * K + 7 + 1 = 12 * K + 8 := by omega
  have e2 : 12 * K + 7 + 2 = 12 * K + 9 := by omega
  rw [e1, e2, h1, h2, ite_f t_ne_f, ite_t (rfl : (false : Bool) = false)]
  omega

theorem A325533_eq_3_inf (K : Nat) : ∃ n, n ≥ K ∧ A325533 n = 3 := by
  have ⟨h0, h1, h2, h3⟩ := comp_diff_three_inf K
  rcases A325443_surj (by omega) h0 with ⟨n, hn⟩
  have hle := A325443_le n
  refine ⟨n, by omega, ?_⟩
  change nextOutS (A325443 n) - A325443 n = 3
  rw [hn]
  unfold nextOutS
  have e1 : 36 * K + 3 + 1 = 36 * K + 4 := by omega
  have e2 : 36 * K + 3 + 2 = 36 * K + 5 := by omega
  have e3 : 36 * K + 3 + 3 = 36 * K + 6 := by omega
  rw [e1, e2, e3, h1, h2, h3, ite_f t_ne_f, ite_f t_ne_f, ite_t (rfl : (false : Bool) = false)]
  omega

theorem A325533_eq_4_inf (K : Nat) : ∃ n, n ≥ K ∧ A325533 n = 4 := by
  have ⟨h0, h1, h2, h3, _⟩ := comp_diff_four_inf K
  rcases A325443_surj (by omega) h0 with ⟨n, hn⟩
  have hle := A325443_le n
  refine ⟨n, by omega, ?_⟩
  change nextOutS (A325443 n) - A325443 n = 4
  rw [hn]
  unfold nextOutS
  have e1 : 108 * K + 15 + 1 = 108 * K + 16 := by omega
  have e2 : 108 * K + 15 + 2 = 108 * K + 17 := by omega
  have e3 : 108 * K + 15 + 3 = 108 * K + 18 := by omega
  rw [e1, e2, e3, h1, h2, h3, ite_f t_ne_f, ite_f t_ne_f, ite_f t_ne_f]
  omega

/-! ## Section 6: Valuation Recurrences & Explicit Error Bounds -/

def countUpTo (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countUpTo P n + if P (n + 1) then 1 else 0

theorem countUpTo_zero (P : Nat → Bool) : countUpTo P 0 = 0 := rfl
theorem countUpTo_succ (P : Nat → Bool) (n : Nat) :
    countUpTo P (n + 1) = countUpTo P n + if P (n + 1) then 1 else 0 := rfl

theorem countUpTo_pred_succ (P : Nat → Bool) {k : Nat} (hk : k ≥ 1) :
    countUpTo P k = countUpTo P (k - 1) + if P k then 1 else 0 := by
  cases k with
  | zero => omega
  | succ _ => rfl

theorem countUpTo_add6 (P : Nat → Bool) (a : Nat) :
    countUpTo P (a + 6) = countUpTo P a +
      (if P (a + 1) then 1 else 0) + (if P (a + 2) then 1 else 0) +
      (if P (a + 3) then 1 else 0) + (if P (a + 4) then 1 else 0) +
      (if P (a + 5) then 1 else 0) + (if P (a + 6) then 1 else 0) := rfl

theorem countUpTo_mono_diff (P : Nat → Bool) {a b : Nat} (hab : a ≤ b) :
    countUpTo P a ≤ countUpTo P b ∧ countUpTo P b ≤ countUpTo P a + (b - a) := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | succ k ih =>
    by_cases heq : a = k + 1
    · subst heq
      omega
    have ⟨h1, h2⟩ := ih (by omega)
    rw [countUpTo_succ]
    cases P (k + 1)
    · rw [ite_f f_ne_t]
      omega
    · rw [ite_t (rfl : (true : Bool) = true)]
      omega

theorem countUpTo_range_false (P : Nat → Bool) {a b : Nat} (hab : a ≤ b)
    (hf : ∀ z, a < z → z ≤ b → P z = false) : countUpTo P b = countUpTo P a := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    rfl
  | succ k ih =>
    by_cases heq : a = k + 1
    · subst heq
      rfl
    rw [countUpTo_succ, hf (k + 1) (by omega) (by omega), ite_f f_ne_t, Nat.add_zero]
    exact ih (by omega) (fun z h1 h2 => hf z h1 (by omega))

def F3 (N : Nat) : Nat := countUpTo (fun k => decide (v3 k % 2 = 0)) N
def F2 (N : Nat) : Nat := countUpTo (fun k => decide (v2 k % 2 = 0)) N
def G  (M : Nat) : Nat := countUpTo (fun k => decide (v2 k % 2 = 0 ∧ v3 k % 2 = 0)) M

theorem F3_zero : F3 0 = 0 := rfl
theorem F2_zero : F2 0 = 0 := rfl
theorem G_zero  : G  0 = 0 := rfl

theorem F3_succ (n : Nat) : F3 (n + 1) = F3 n + if v3 (n + 1) % 2 = 0 then 1 else 0 := by
  unfold F3
  rw [countUpTo_succ]
  simp only [decide_eq_true_eq]

theorem F2_succ (n : Nat) : F2 (n + 1) = F2 n + if v2 (n + 1) % 2 = 0 then 1 else 0 := by
  unfold F2
  rw [countUpTo_succ]
  simp only [decide_eq_true_eq]

theorem G_succ (n : Nat) :
    G (n + 1) = G n + if v2 (n + 1) % 2 = 0 ∧ v3 (n + 1) % 2 = 0 then 1 else 0 := by
  unfold G
  rw [countUpTo_succ]
  simp only [decide_eq_true_eq]

theorem F3_rec (N : Nat) : F3 N + F3 (N / 3) = N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    by_cases h3 : (n + 1) % 3 = 0
    · have hd : (n + 1) / 3 = n / 3 + 1 := by omega
      rw [hd, F3_succ, F3_succ]
      have hv : v3 (n + 1) = 1 + v3 (n / 3 + 1) := by
        rw [v3_dvd (by omega) h3, hd]
      rw [hv]
      by_cases hp : v3 (n / 3 + 1) % 2 = 0
      · rw [ite_f (by omega : ¬((1 + v3 (n / 3 + 1)) % 2 = 0)), ite_t hp]
        omega
      · rw [ite_t (by omega : (1 + v3 (n / 3 + 1)) % 2 = 0), ite_f hp]
        omega
    · have hd : (n + 1) / 3 = n / 3 := by omega
      rw [hd, F3_succ, v3_not_dvd h3, ite_t (by omega : 0 % 2 = 0)]
      omega

theorem F3_bound (N : Nat) :
    4 * F3 N ≤ 3 * N + 2 * d3 N ∧ 3 * N ≤ 4 * F3 N + 2 * d3 N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h0 : N = 0
    · subst h0
      simp [F3_zero, d3_zero]
    have ⟨_, _⟩ := ih (N / 3) (by omega)
    have := F3_rec N
    have := d3_pos (by omega : N > 0)
    omega

theorem F2_rec (N : Nat) : F2 N + F2 (N / 2) = N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    by_cases h2 : (n + 1) % 2 = 0
    · have hd : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [hd, F2_succ, F2_succ]
      have hv : v2 (n + 1) = 1 + v2 (n / 2 + 1) := by
        rw [v2_dvd (by omega) h2, hd]
      rw [hv]
      by_cases hp : v2 (n / 2 + 1) % 2 = 0
      · rw [ite_f (by omega : ¬((1 + v2 (n / 2 + 1)) % 2 = 0)), ite_t hp]
        omega
      · rw [ite_t (by omega : (1 + v2 (n / 2 + 1)) % 2 = 0), ite_f hp]
        omega
    · have hd : (n + 1) / 2 = n / 2 := by omega
      rw [hd, F2_succ, v2_not_dvd h2, ite_t (by omega : 0 % 2 = 0)]
      omega

theorem F2_bound (N : Nat) :
    3 * F2 N ≤ 2 * N + d2 N ∧ 2 * N ≤ 3 * F2 N + d2 N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    by_cases h0 : N = 0
    · subst h0
      simp [F2_zero, d2_zero]
    have ⟨_, _⟩ := ih (N / 2) (by omega)
    have := F2_rec N
    have := d2_pos (by omega : N > 0)
    omega

theorem G_rec (M : Nat) : G M + G (M / 2) = F3 M := by
  induction M with
  | zero => rfl
  | succ n ih =>
    by_cases h2 : (n + 1) % 2 = 0
    · have hd : (n + 1) / 2 = n / 2 + 1 := by omega
      rw [hd, G_succ, G_succ, F3_succ]
      have hv2 : v2 (n + 1) = 1 + v2 (n / 2 + 1) := by
        rw [v2_dvd (by omega) h2, hd]
      have hv3 : v3 (n + 1) = v3 (n / 2 + 1) := by
        have hm : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hm, v3_mul_two]
      rw [hv2, hv3]
      by_cases p2 : v2 (n / 2 + 1) % 2 = 0 <;> by_cases p3 : v3 (n / 2 + 1) % 2 = 0
      · rw [ite_f (by omega : ¬((1 + v2 (n / 2 + 1)) % 2 = 0 ∧ v3 (n / 2 + 1) % 2 = 0)),
            ite_t (⟨p2, p3⟩ : v2 (n / 2 + 1) % 2 = 0 ∧ v3 (n / 2 + 1) % 2 = 0), ite_t p3]
        omega
      · rw [ite_f (fun h => p3 h.2 : ¬((1 + v2 (n / 2 + 1)) % 2 = 0 ∧ v3 (n / 2 + 1) % 2 = 0)),
            ite_f (fun h => p3 h.2 : ¬(v2 (n / 2 + 1) % 2 = 0 ∧ v3 (n / 2 + 1) % 2 = 0)), ite_f p3]
        omega
      · rw [ite_t (⟨by omega, p3⟩ : (1 + v2 (n / 2 + 1)) % 2 = 0 ∧ v3 (n / 2 + 1) % 2 = 0),
            ite_f (fun h => p2 h.1 : ¬(v2 (n / 2 + 1) % 2 = 0 ∧ v3 (n / 2 + 1) % 2 = 0)), ite_t p3]
        omega
      · rw [ite_f (fun h => p3 h.2 : ¬((1 + v2 (n / 2 + 1)) % 2 = 0 ∧ v3 (n / 2 + 1) % 2 = 0)),
            ite_f (fun h => p3 h.2 : ¬(v2 (n / 2 + 1) % 2 = 0 ∧ v3 (n / 2 + 1) % 2 = 0)), ite_f p3]
        omega
    · have hd : (n + 1) / 2 = n / 2 := by omega
      rw [hd, G_succ, F3_succ, v2_not_dvd h2]
      by_cases p3 : v3 (n + 1) % 2 = 0
      · rw [ite_t (⟨by omega, p3⟩ : 0 % 2 = 0 ∧ v3 (n + 1) % 2 = 0), ite_t p3]
        omega
      · rw [ite_f (fun h => p3 h.2 : ¬(0 % 2 = 0 ∧ v3 (n + 1) % 2 = 0)), ite_f p3]
        omega

def E23 (M : Nat) : Nat := d2 M * (2 * d3 M + 1)

theorem E23_mono {a b : Nat} (h : a ≤ b) : E23 a ≤ E23 b :=
  Nat.mul_le_mul (d2_mono h) (by have := d3_mono h; omega)

theorem G_bound (M : Nat) : 4 * G M ≤ 2 * M + E23 M ∧ 2 * M ≤ 4 * G M + E23 M := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases h0 : M = 0
    · subst h0
      simp [G_zero, E23, d2_zero]
    have ⟨_, _⟩ := ih (M / 2) (by omega)
    have ⟨_, _⟩ := F3_bound M
    have := G_rec M
    have hE : E23 (M / 2) + 2 * d3 M + 1 ≤ E23 M := by
      unfold E23
      have hd2 := d2_pos (by omega : M > 0)
      have hd3 := d3_mono (a := M / 2) (b := M) (by omega)
      have hm1 := Nat.mul_le_mul_left (d2 (M / 2)) (by omega : 2 * d3 (M / 2) + 1 ≤ 2 * d3 M + 1)
      rw [hd2, Nat.add_mul, Nat.one_mul]
      omega
    omega

/-! ## Section 7: Exact Densities (3/8, 29/144, 83/144) -/

def evenCount  (N : Nat) : Nat := countUpTo (fun x => decide (x % 2 = 0 ∧ inS x = true)) N
def oddCount   (N : Nat) : Nat := countUpTo (fun x => decide (x % 2 = 1 ∧ inS x = true)) N
def totalCount (N : Nat) : Nat := countUpTo inS N

theorem totalCount_succ (n : Nat) :
    totalCount (n + 1) = totalCount n + if inS (n + 1) = true then 1 else 0 := rfl

theorem evenCount_succ (n : Nat) :
    evenCount (n + 1) = evenCount n + if (n + 1) % 2 = 0 ∧ inS (n + 1) = true then 1 else 0 := by
  unfold evenCount
  rw [countUpTo_succ]
  simp only [decide_eq_true_eq]

theorem oddCount_succ (n : Nat) :
    oddCount (n + 1) = oddCount n + if (n + 1) % 2 = 1 ∧ inS (n + 1) = true then 1 else 0 := by
  unfold oddCount
  rw [countUpTo_succ]
  simp only [decide_eq_true_eq]

theorem evenCount_add6 (a : Nat) :
    evenCount (a + 6) = evenCount a +
      (if (a + 1) % 2 = 0 ∧ inS (a + 1) = true then 1 else 0) +
      (if (a + 2) % 2 = 0 ∧ inS (a + 2) = true then 1 else 0) +
      (if (a + 3) % 2 = 0 ∧ inS (a + 3) = true then 1 else 0) +
      (if (a + 4) % 2 = 0 ∧ inS (a + 4) = true then 1 else 0) +
      (if (a + 5) % 2 = 0 ∧ inS (a + 5) = true then 1 else 0) +
      (if (a + 6) % 2 = 0 ∧ inS (a + 6) = true then 1 else 0) := by
  unfold evenCount
  rw [countUpTo_add6]
  simp only [decide_eq_true_eq]

theorem oddCount_add6 (a : Nat) :
    oddCount (a + 6) = oddCount a +
      (if (a + 1) % 2 = 1 ∧ inS (a + 1) = true then 1 else 0) +
      (if (a + 2) % 2 = 1 ∧ inS (a + 2) = true then 1 else 0) +
      (if (a + 3) % 2 = 1 ∧ inS (a + 3) = true then 1 else 0) +
      (if (a + 4) % 2 = 1 ∧ inS (a + 4) = true then 1 else 0) +
      (if (a + 5) % 2 = 1 ∧ inS (a + 5) = true then 1 else 0) +
      (if (a + 6) % 2 = 1 ∧ inS (a + 6) = true then 1 else 0) := by
  unfold oddCount
  rw [countUpTo_add6]
  simp only [decide_eq_true_eq]

theorem totalCount_eq_even_add_odd (N : Nat) : totalCount N = evenCount N + oddCount N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    rw [totalCount_succ, evenCount_succ, oddCount_succ]
    by_cases h2 : (n + 1) % 2 = 0 <;> cases hs : inS (n + 1)
    · rw [ite_f f_ne_t, ite_f (fun h => f_ne_t h.2), ite_f (fun h => f_ne_t h.2)]
      omega
    · rw [ite_t (rfl : (true : Bool) = true), ite_t ⟨h2, rfl⟩, ite_f (fun h => by omega)]
      omega
    · rw [ite_f f_ne_t, ite_f (fun h => f_ne_t h.2), ite_f (fun h => f_ne_t h.2)]
      omega
    · rw [ite_t (rfl : (true : Bool) = true), ite_f (fun h => h2 h.1), ite_t ⟨by omega, rfl⟩]
      omega

theorem evenCount_block (M : Nat) : evenCount (6 * M + 3) + F3 M = 3 * M + 1 := by
  induction M with
  | zero =>
    have h2 : inS 2 = true := inS_even_not_dvd3 (by omega) (by omega) (by omega)
    change evenCount 3 + F3 0 = 1
    rw [F3_zero, evenCount_succ, evenCount_succ, evenCount_succ]
    change (0 + (if 1 % 2 = 0 ∧ inS 1 = true then 1 else 0) +
                (if 2 % 2 = 0 ∧ inS 2 = true then 1 else 0) +
                (if 3 % 2 = 0 ∧ inS 3 = true then 1 else 0)) + 0 = 1
    simp [h2]
  | succ M ih =>
    have h6 : 6 * (M + 1) + 3 = (6 * M + 3) + 6 := by omega
    rw [h6, evenCount_add6, F3_succ]
    have e4 : 6 * M + 3 + 1 = 6 * M + 4 := by omega
    have e5 : 6 * M + 3 + 2 = 6 * M + 5 := by omega
    have e6 : 6 * M + 3 + 3 = 6 * (M + 1) := by omega
    have e7 : 6 * M + 3 + 4 = 6 * M + 7 := by omega
    have e8 : 6 * M + 3 + 5 = 6 * M + 8 := by omega
    have e9 : 6 * M + 3 + 6 = 6 * M + 9 := by omega
    rw [e4, e5, e6, e7, e8, e9]
    have c4 : (6 * M + 4) % 2 = 0 ∧ inS (6 * M + 4) = true :=
      ⟨by omega, inS_even_not_dvd3 (by omega) (by omega) (by omega)⟩
    have c5 : ¬((6 * M + 5) % 2 = 0 ∧ inS (6 * M + 5) = true) := fun h => by omega
    have c7 : ¬((6 * M + 7) % 2 = 0 ∧ inS (6 * M + 7) = true) := fun h => by omega
    have c8 : (6 * M + 8) % 2 = 0 ∧ inS (6 * M + 8) = true :=
      ⟨by omega, inS_even_not_dvd3 (by omega) (by omega) (by omega)⟩
    have c9 : ¬((6 * M + 9) % 2 = 0 ∧ inS (6 * M + 9) = true) := fun h => by omega
    rw [ite_t c4, ite_f c5, ite_f c7, ite_t c8, ite_f c9]
    have h6iff : inS (6 * (M + 1)) = true ↔ v3 (M + 1) % 2 ≠ 0 := by
      rw [lemma1_even (6 * (M + 1)) (by omega) (by omega), v3_mul_six (by omega)]
      omega
    by_cases hv : v3 (M + 1) % 2 = 0
    · rw [ite_f (fun h => (h6iff.mp h.2) hv : ¬((6 * (M + 1)) % 2 = 0 ∧ inS (6 * (M + 1)) = true)),
          ite_t hv]
      omega
    · rw [ite_t (⟨by omega, h6iff.mpr hv⟩ : (6 * (M + 1)) % 2 = 0 ∧ inS (6 * (M + 1)) = true),
          ite_f hv]
      omega

theorem oddCount_block (M : Nat) :
    oddCount (6 * M + 3) + M / 2 + F2 M = 2 * M + F3 (M / 2) + 1 := by
  induction M with
  | zero =>
    have h3 : inS 3 = false := theoremA_no_odd_mul_three 3 (by omega)
    change oddCount 3 + 0 + F2 0 = 0 + F3 0 + 1
    rw [F2_zero, F3_zero, oddCount_succ, oddCount_succ, oddCount_succ]
    change (0 + (if 1 % 2 = 1 ∧ inS 1 = true then 1 else 0) +
                (if 2 % 2 = 1 ∧ inS 2 = true then 1 else 0) +
                (if 3 % 2 = 1 ∧ inS 3 = true then 1 else 0)) + 0 + 0 = 0 + 0 + 1
    simp [inS_one, h3]
  | succ M ih =>
    have h6 : 6 * (M + 1) + 3 = (6 * M + 3) + 6 := by omega
    rw [h6, oddCount_add6, F2_succ]
    have e4 : 6 * M + 3 + 1 = 6 * M + 4 := by omega
    have e5 : 6 * M + 3 + 2 = 6 * M + 5 := by omega
    have e6 : 6 * M + 3 + 3 = 6 * M + 6 := by omega
    have e7 : 6 * M + 3 + 4 = 6 * M + 7 := by omega
    have e8 : 6 * M + 3 + 5 = 6 * M + 8 := by omega
    have e9 : 6 * M + 3 + 6 = 6 * M + 9 := by omega
    rw [e4, e5, e6, e7, e8, e9]
    have h9 := theoremA_no_odd_mul_three (6 * M + 9) (by omega)
    rw [ite_f (fun h => by omega : ¬((6 * M + 4) % 2 = 1 ∧ inS (6 * M + 4) = true)),
        ite_f (fun h => by omega : ¬((6 * M + 6) % 2 = 1 ∧ inS (6 * M + 6) = true)),
        ite_f (fun h => by omega : ¬((6 * M + 8) % 2 = 1 ∧ inS (6 * M + 8) = true)),
        ite_f (fun h => by rw [h9] at h; exact f_ne_t h.2 : ¬((6 * M + 9) % 2 = 1 ∧ inS (6 * M + 9) = true))]
    have h7iff : inS (6 * M + 7) = true ↔ v2 (M + 1) % 2 ≠ 0 := by
      rw [propB_mod6_1 (y := 6 * M + 7) (by omega) (by omega)]
      have hs : 6 * M + 7 - 1 = 6 * (M + 1) := by omega
      rw [hs, v2_mul_six (by omega)]
      omega
    have h7pair :
        (if (6 * M + 7) % 2 = 1 ∧ inS (6 * M + 7) = true then 1 else 0) +
        (if v2 (M + 1) % 2 = 0 then 1 else 0) = 1 := by
      by_cases hv2 : v2 (M + 1) % 2 = 0
      · rw [ite_f (fun h => (h7iff.mp h.2) hv2 : ¬((6 * M + 7) % 2 = 1 ∧ inS (6 * M + 7) = true)), ite_t hv2]
      · rw [ite_t (⟨by omega, h7iff.mpr hv2⟩ : (6 * M + 7) % 2 = 1 ∧ inS (6 * M + 7) = true), ite_f hv2]
    by_cases hM : M % 2 = 0
    · have hd : (M + 1) / 2 = M / 2 := by omega
      rw [hd, ite_t (⟨by omega, propC_mod12_5 (by omega)⟩ : (6 * M + 5) % 2 = 1 ∧ inS (6 * M + 5) = true)]
      omega
    · have hd : (M + 1) / 2 = M / 2 + 1 := by omega
      have h5iff : inS (6 * M + 5) = true ↔ v3 (M / 2 + 1) % 2 = 0 := by
        rw [propC_mod12_11 (y := 6 * M + 5) (by omega)]
        have ha : 6 * M + 5 + 1 = 6 * (2 * (M / 2 + 1)) := by omega
        rw [ha, v3_mul_six (by omega), v3_mul_two]
        omega
      rw [hd, F3_succ]
      by_cases hv3 : v3 (M / 2 + 1) % 2 = 0
      · rw [ite_t (⟨by omega, h5iff.mpr hv3⟩ : (6 * M + 5) % 2 = 1 ∧ inS (6 * M + 5) = true), ite_t hv3]
        omega
      · rw [ite_f (fun h => hv3 (h5iff.mp h.2) : ¬((6 * M + 5) % 2 = 1 ∧ inS (6 * M + 5) = true)), ite_f hv3]
        omega

theorem countUpTo_near_block (P : Nat → Bool) (N : Nat) :
    countUpTo P N ≤ countUpTo P (6 * (N / 6) + 3) + 2 ∧
    countUpTo P (6 * (N / 6) + 3) ≤ countUpTo P N + 3 := by
  by_cases h : N ≤ 6 * (N / 6) + 3
  · have ⟨_, _⟩ := countUpTo_mono_diff P h
    omega
  · have ⟨_, _⟩ := countUpTo_mono_diff P (by omega : 6 * (N / 6) + 3 ≤ N)
    omega

theorem evenCount_density (N : Nat) :
    8 * evenCount N ≤ 3 * N + 4 * d3 N + 32 ∧ 3 * N ≤ 8 * evenCount N + 4 * d3 N + 32 := by
  let M := N / 6
  have ⟨hc1, hc2⟩ := countUpTo_near_block (fun x => decide (x % 2 = 0 ∧ inS x = true)) N
  have := evenCount_block M
  have ⟨_, _⟩ := F3_bound M
  have := d3_mono (a := M) (b := N) (by omega)
  change evenCount N ≤ evenCount (6 * M + 3) + 2 at hc1
  change evenCount (6 * M + 3) ≤ evenCount N + 3 at hc2
  omega

theorem oddCount_density (N : Nat) :
    144 * oddCount N ≤ 29 * N + 48 * d2 N + 72 * d3 N + 450 ∧
    29 * N ≤ 144 * oddCount N + 48 * d2 N + 72 * d3 N + 450 := by
  let M := N / 6
  have ⟨hc1, hc2⟩ := countUpTo_near_block (fun x => decide (x % 2 = 1 ∧ inS x = true)) N
  have := oddCount_block M
  have ⟨_, _⟩ := F2_bound M
  have ⟨_, _⟩ := F3_bound (M / 2)
  have := d2_mono (a := M) (b := N) (by omega)
  have := d3_mono (a := M / 2) (b := N) (by omega)
  change oddCount N ≤ oddCount (6 * M + 3) + 2 at hc1
  change oddCount (6 * M + 3) ≤ oddCount N + 3 at hc2
  omega

theorem totalCount_density (N : Nat) :
    144 * totalCount N ≤ 83 * N + 48 * d2 N + 144 * d3 N + 1026 ∧
    83 * N ≤ 144 * totalCount N + 48 * d2 N + 144 * d3 N + 1026 := by
  have := totalCount_eq_even_add_odd N
  have ⟨_, _⟩ := evenCount_density N
  have ⟨_, _⟩ := oddCount_density N
  omega

/-! ## Section 8: Exact Gap Frequencies (34/83, 37/83, 12/83) -/

def gapAt (x : Nat) : Nat := if inS x = true then nextInS x - x else 0

theorem gapAt_eval (x : Nat) :
    gapAt x = if inS x = true then (if inS (x + 1) = true then 1 else if inS (x + 2) = true then 2 else 3) else 0 := by
  unfold gapAt nextInS
  cases inS x
  · simp
  · cases inS (x + 1)
    · cases inS (x + 2) <;> simp
    · simp

theorem gapAt_one : gapAt 1 = 1 := by
  have h2 := inS_even_not_dvd3 (y := 2) (by omega) (by omega) (by omega)
  simp [gapAt_eval, inS_one, h2]

theorem gapAt_two : gapAt 2 = 2 := by
  have h2 := inS_even_not_dvd3 (y := 2) (by omega) (by omega) (by omega)
  have h3 := theoremA_no_odd_mul_three 3 (by omega)
  have h4 := inS_even_not_dvd3 (y := 4) (by omega) (by omega) (by omega)
  simp [gapAt_eval, h2, h3, h4]

theorem gapAt_three : gapAt 3 = 0 := by
  have h3 := theoremA_no_odd_mul_three 3 (by omega)
  simp [gapAt_eval, h3]

def gapCount (d N : Nat) : Nat := countUpTo (fun x => decide (gapAt x = d)) N

theorem gapCount_succ (d n : Nat) :
    gapCount d (n + 1) = gapCount d n + if gapAt (n + 1) = d then 1 else 0 := by
  unfold gapCount
  rw [countUpTo_succ]
  simp only [decide_eq_true_eq]

theorem gapCount_add6 (d a : Nat) :
    gapCount d (a + 6) = gapCount d a +
      (if gapAt (a + 1) = d then 1 else 0) + (if gapAt (a + 2) = d then 1 else 0) +
      (if gapAt (a + 3) = d then 1 else 0) + (if gapAt (a + 4) = d then 1 else 0) +
      (if gapAt (a + 5) = d then 1 else 0) + (if gapAt (a + 6) = d then 1 else 0) := by
  unfold gapCount
  rw [countUpTo_add6]
  simp only [decide_eq_true_eq]

def b2n (b : Bool) : Nat := if b = true then 1 else 0

def blockG1 (b5 b6 b7 : Bool) : Nat :=
  (if (if b5 = true then 1 else if b6 = true then 2 else 3) = 1 then 1 else 0) +
  (if (if b5 = true then (if b6 = true then 1 else if b7 = true then 2 else 3) else 0) = 1 then 1 else 0) +
  (if (if b6 = true then (if b7 = true then 1 else 2) else 0) = 1 then 1 else 0) +
  (if (if b7 = true then 1 else 0) = 1 then 1 else 0)

def blockG3 (b5 b6 b7 : Bool) : Nat :=
  (if (if b5 = true then 1 else if b6 = true then 2 else 3) = 3 then 1 else 0) +
  (if (if b5 = true then (if b6 = true then 1 else if b7 = true then 2 else 3) else 0) = 3 then 1 else 0) +
  (if (if b6 = true then (if b7 = true then 1 else 2) else 0) = 3 then 1 else 0) +
  (if (if b7 = true then 1 else 0) = 3 then 1 else 0)

theorem gap_pattern_check (pm p2 p3 : Bool) (hvalid : pm = false → p2 = true) :
    blockG3 ((!pm) || p3) (!p3) (!p2) = b2n (p2 && p3) ∧
    blockG1 ((!pm) || p3) (!p3) (!p2) + 2 * b2n p2 + 2 * b2n pm + 2 * b2n p3 =
      4 + b2n (p2 && p3) + 2 * b2n (pm && p3) := by
  cases pm
  · cases p2
    · exact absurd (hvalid rfl) f_ne_t
    · cases p3 <;> decide
  · cases p2 <;> cases p3 <;> decide

theorem b2n_dec {P : Prop} [Decidable P] : b2n (decide P) = if P then 1 else 0 := by
  unfold b2n
  by_cases h : P <;> simp [h]

theorem b2n_and_dec {P Q : Prop} [Decidable P] [Decidable Q] :
    b2n (decide P && decide Q) = if P ∧ Q then 1 else 0 := by
  unfold b2n
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]

theorem gap_block_counts (M : Nat) :
    let m := M + 1
    ((if gapAt (6 * M + 4) = 3 then 1 else 0) + (if gapAt (6 * M + 5) = 3 then 1 else 0) +
     (if gapAt (6 * M + 6) = 3 then 1 else 0) + (if gapAt (6 * M + 7) = 3 then 1 else 0) +
     (if gapAt (6 * M + 8) = 3 then 1 else 0) + (if gapAt (6 * M + 9) = 3 then 1 else 0) =
      if v2 m % 2 = 0 ∧ v3 m % 2 = 0 then 1 else 0) ∧
    (((if gapAt (6 * M + 4) = 1 then 1 else 0) + (if gapAt (6 * M + 5) = 1 then 1 else 0) +
      (if gapAt (6 * M + 6) = 1 then 1 else 0) + (if gapAt (6 * M + 7) = 1 then 1 else 0) +
      (if gapAt (6 * M + 8) = 1 then 1 else 0) + (if gapAt (6 * M + 9) = 1 then 1 else 0)) +
      2 * (if v2 m % 2 = 0 then 1 else 0) + 2 * (if m % 2 = 0 then 1 else 0) +
      2 * (if v3 m % 2 = 0 then 1 else 0) =
      4 + (if v2 m % 2 = 0 ∧ v3 m % 2 = 0 then 1 else 0) +
          2 * (if m % 2 = 0 ∧ v3 m % 2 = 0 then 1 else 0)) := by
  intro m
  have h4 := inS_even_not_dvd3 (y := 6 * M + 4) (by omega) (by omega) (by omega)
  have h8 := inS_even_not_dvd3 (y := 6 * M + 8) (by omega) (by omega) (by omega)
  have h9 := theoremA_no_odd_mul_three (6 * M + 9) (by omega)
  have h10 := inS_even_not_dvd3 (y := 6 * M + 10) (by omega) (by omega) (by omega)
  have a41 : 6 * M + 4 + 1 = 6 * M + 5 := by omega
  have a42 : 6 * M + 4 + 2 = 6 * M + 6 := by omega
  have a51 : 6 * M + 5 + 1 = 6 * M + 6 := by omega
  have a52 : 6 * M + 5 + 2 = 6 * M + 7 := by omega
  have a61 : 6 * M + 6 + 1 = 6 * M + 7 := by omega
  have a62 : 6 * M + 6 + 2 = 6 * M + 8 := by omega
  have a71 : 6 * M + 7 + 1 = 6 * M + 8 := by omega
  have a81 : 6 * M + 8 + 1 = 6 * M + 9 := by omega
  have a82 : 6 * M + 8 + 2 = 6 * M + 10 := by omega
  have g4e : gapAt (6 * M + 4) = if inS (6 * M + 5) = true then 1 else if inS (6 * M + 6) = true then 2 else 3 := by
    rw [gapAt_eval, h4, ite_t (rfl : (true : Bool) = true), a41, a42]
  have g5e : gapAt (6 * M + 5) = if inS (6 * M + 5) = true then (if inS (6 * M + 6) = true then 1 else if inS (6 * M + 7) = true then 2 else 3) else 0 := by
    rw [gapAt_eval, a51, a52]
  have g6e : gapAt (6 * M + 6) = if inS (6 * M + 6) = true then (if inS (6 * M + 7) = true then 1 else 2) else 0 := by
    rw [gapAt_eval, a61, a62, h8, ite_t (rfl : (true : Bool) = true)]
  have g7e : gapAt (6 * M + 7) = if inS (6 * M + 7) = true then 1 else 0 := by
    rw [gapAt_eval, a71, h8, ite_t (rfl : (true : Bool) = true)]
  have g8e : gapAt (6 * M + 8) = 2 := by
    rw [gapAt_eval, h8, ite_t (rfl : (true : Bool) = true), a81, a82, h9, ite_f f_ne_t, h10, ite_t (rfl : (true : Bool) = true)]
  have g9e : gapAt (6 * M + 9) = 0 := by
    rw [gapAt_eval, h9, ite_f f_ne_t]
  have h5b : inS (6 * M + 5) = ((!decide (m % 2 = 0)) || decide (v3 m % 2 = 0)) := by
    by_cases hm2 : m % 2 = 0
    · simp only [hm2, decide_true, Bool.not_true, Bool.false_or]
      apply bool_eq_decide_of_iff
      rw [propC_mod12_11 (y := 6 * M + 5) (by omega)]
      have e : 6 * M + 5 + 1 = 6 * m := by omega
      rw [e, v3_mul_six (by omega)]
      omega
    · simp only [hm2, decide_false, Bool.not_false, Bool.true_or]
      exact propC_mod12_5 (by omega)
  have h6b : inS (6 * M + 6) = !decide (v3 m % 2 = 0) := by
    have hiff : inS (6 * M + 6) = true ↔ v3 m % 2 ≠ 0 := by
      have e : 6 * M + 6 = 6 * m := by omega
      rw [e, lemma1_even (6 * m) (by omega) (by omega), v3_mul_six (by omega)]
      omega
    by_cases h3 : v3 m % 2 = 0
    · simp only [h3, decide_true, Bool.not_true]
      cases h : inS (6 * M + 6)
      · rfl
      · exact absurd h3 (hiff.mp h)
    · simp only [h3, decide_false, Bool.not_false]
      exact hiff.mpr h3
  have h7b : inS (6 * M + 7) = !decide (v2 m % 2 = 0) := by
    have hiff : inS (6 * M + 7) = true ↔ v2 m % 2 ≠ 0 := by
      rw [propB_mod6_1 (y := 6 * M + 7) (by omega) (by omega)]
      have e : 6 * M + 7 - 1 = 6 * m := by omega
      rw [e, v2_mul_six (by omega)]
      omega
    by_cases h2 : v2 m % 2 = 0
    · simp only [h2, decide_true, Bool.not_true]
      cases h : inS (6 * M + 7)
      · rfl
      · exact absurd h2 (hiff.mp h)
    · simp only [h2, decide_false, Bool.not_false]
      exact hiff.mpr h2
  have hvalid : decide (m % 2 = 0) = false → decide (v2 m % 2 = 0) = true := by
    intro hpm
    have hodd : m % 2 ≠ 0 := fun h => by simp [h] at hpm
    simp [v2_not_dvd hodd]
  have ⟨hc3, hc1⟩ := gap_pattern_check (decide (m % 2 = 0)) (decide (v2 m % 2 = 0)) (decide (v3 m % 2 = 0)) hvalid
  rw [b2n_and_dec] at hc3
  rw [b2n_dec, b2n_dec, b2n_dec, b2n_and_dec, b2n_and_dec] at hc1
  unfold blockG3 at hc3
  unfold blockG1 at hc1
  rw [g4e, g5e, g6e, g7e, g8e, g9e, h5b, h6b, h7b]
  have z1 : (if (2 : Nat) = 1 then 1 else 0) = 0 := rfl
  have z2 : (if (0 : Nat) = 1 then 1 else 0) = 0 := rfl
  have z3 : (if (2 : Nat) = 3 then 1 else 0) = 0 := rfl
  have z4 : (if (0 : Nat) = 3 then 1 else 0) = 0 := rfl
  simp only [z1, z2, z3, z4, Nat.add_zero]
  exact ⟨hc3, hc1⟩

theorem gap3_block (M : Nat) : gapCount 3 (6 * M + 3) = G M := by
  induction M with
  | zero =>
    change gapCount 3 3 = G 0
    rw [G_zero, gapCount_succ, gapCount_succ, gapCount_succ]
    change 0 + (if gapAt 1 = 3 then 1 else 0) + (if gapAt 2 = 3 then 1 else 0) + (if gapAt 3 = 3 then 1 else 0) = 0
    rw [gapAt_one, gapAt_two, gapAt_three]
    rfl
  | succ M ih =>
    have h6 : 6 * (M + 1) + 3 = (6 * M + 3) + 6 := by omega
    rw [h6, gapCount_add6, G_succ]
    have e4 : 6 * M + 3 + 1 = 6 * M + 4 := by omega
    have e5 : 6 * M + 3 + 2 = 6 * M + 5 := by omega
    have e6 : 6 * M + 3 + 3 = 6 * M + 6 := by omega
    have e7 : 6 * M + 3 + 4 = 6 * M + 7 := by omega
    have e8 : 6 * M + 3 + 5 = 6 * M + 8 := by omega
    have e9 : 6 * M + 3 + 6 = 6 * M + 9 := by omega
    rw [e4, e5, e6, e7, e8, e9]
    have := (gap_block_counts M).1
    omega

theorem gap1_block (M : Nat) :
    gapCount 1 (6 * M + 3) + 2 * F2 M + 2 * (M / 2) + 2 * F3 M =
      4 * M + G M + 2 * F3 (M / 2) + 1 := by
  induction M with
  | zero =>
    change gapCount 1 3 + 2 * F2 0 + 2 * 0 + 2 * F3 0 = 0 + G 0 + 2 * F3 0 + 1
    rw [F2_zero, F3_zero, G_zero, gapCount_succ, gapCount_succ, gapCount_succ]
    change (0 + (if gapAt 1 = 1 then 1 else 0) + (if gapAt 2 = 1 then 1 else 0) +
                (if gapAt 3 = 1 then 1 else 0)) + 0 + 0 + 0 = 0 + 0 + 0 + 1
    rw [gapAt_one, gapAt_two, gapAt_three]
    rfl
  | succ M ih =>
    have h6 : 6 * (M + 1) + 3 = (6 * M + 3) + 6 := by omega
    rw [h6, gapCount_add6, F2_succ, F3_succ, G_succ]
    have e4 : 6 * M + 3 + 1 = 6 * M + 4 := by omega
    have e5 : 6 * M + 3 + 2 = 6 * M + 5 := by omega
    have e6 : 6 * M + 3 + 3 = 6 * M + 6 := by omega
    have e7 : 6 * M + 3 + 4 = 6 * M + 7 := by omega
    have e8 : 6 * M + 3 + 5 = 6 * M + 8 := by omega
    have e9 : 6 * M + 3 + 6 = 6 * M + 9 := by omega
    rw [e4, e5, e6, e7, e8, e9]
    have hg := (gap_block_counts M).2
    by_cases hM : (M + 1) % 2 = 0
    · have hd : (M + 1) / 2 = M / 2 + 1 := by omega
      have hv3 : v3 (M / 2 + 1) = v3 (M + 1) := by
        have hm : M + 1 = 2 * (M / 2 + 1) := by omega
        rw [hm, v3_mul_two]
      rw [hd, F3_succ, hv3]
      rw [ite_t hM] at hg
      by_cases p3 : v3 (M + 1) % 2 = 0
      · rw [ite_t (⟨hM, p3⟩ : (M + 1) % 2 = 0 ∧ v3 (M + 1) % 2 = 0)] at hg
        rw [ite_t p3] at hg ⊢
        omega
      · rw [ite_f (fun h => p3 h.2 : ¬((M + 1) % 2 = 0 ∧ v3 (M + 1) % 2 = 0))] at hg
        rw [ite_f p3] at hg ⊢
        omega
    · have hd : (M + 1) / 2 = M / 2 := by omega
      rw [hd]
      rw [ite_f hM, ite_f (fun h => hM h.1 : ¬((M + 1) % 2 = 0 ∧ v3 (M + 1) % 2 = 0))] at hg
      omega

theorem gap3_density (N : Nat) :
    144 * gapCount 3 N ≤ 12 * N + 36 * E23 N + 492 ∧
    12 * N ≤ 144 * gapCount 3 N + 36 * E23 N + 492 := by
  let M := N / 6
  have ⟨hc1, hc2⟩ := countUpTo_near_block (fun x => decide (gapAt x = 3)) N
  have := gap3_block M
  have ⟨_, _⟩ := G_bound M
  have := E23_mono (a := M) (b := N) (by omega)
  change gapCount 3 N ≤ gapCount 3 (6 * M + 3) + 2 at hc1
  change gapCount 3 (6 * M + 3) ≤ gapCount 3 N + 3 at hc2
  omega

theorem gap1_density (N : Nat) :
    144 * gapCount 1 N ≤ 34 * N + 36 * E23 N + 96 * d2 N + 288 * d3 N + 700 ∧
    34 * N ≤ 144 * gapCount 1 N + 36 * E23 N + 96 * d2 N + 288 * d3 N + 700 := by
  let M := N / 6
  have ⟨hc1, hc2⟩ := countUpTo_near_block (fun x => decide (gapAt x = 1)) N
  have := gap1_block M
  have ⟨_, _⟩ := F2_bound M
  have ⟨_, _⟩ := F3_bound M
  have ⟨_, _⟩ := F3_bound (M / 2)
  have ⟨_, _⟩ := G_bound M
  have := E23_mono (a := M) (b := N) (by omega)
  have := d2_mono (a := M) (b := N) (by omega)
  have := d3_mono (a := M) (b := N) (by omega)
  have := d3_mono (a := M / 2) (b := N) (by omega)
  change gapCount 1 N ≤ gapCount 1 (6 * M + 3) + 2 at hc1
  change gapCount 1 (6 * M + 3) ≤ gapCount 1 N + 3 at hc2
  omega

/-! ## Section 9: Direct Frequencies on A325532(0), ..., A325532(n-1) -/

def countSeqDiff (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => countSeqDiff d n + if A325532 n = d then 1 else 0

theorem totalCount_at_A325442 (n : Nat) : totalCount (A325442 n - 1) = n := by
  induction n with
  | zero => simp [A325442, totalCount, countUpTo_zero]
  | succ n ih =>
    have ha := A325442_inS n
    have hc := A325442_consecutive n
    unfold totalCount at ih ⊢
    rw [countUpTo_range_false inS (by omega) (fun z h1 h2 => hc.2.2 z h1 (by omega)),
        countUpTo_pred_succ inS ha.2, ha.1, ite_t (rfl : (true : Bool) = true)]
    omega

theorem countSeqDiff_eq_gapCount {d : Nat} (hd : d ≥ 1) (n : Nat) :
    countSeqDiff d n = gapCount d (A325442 n - 1) := by
  induction n with
  | zero => simp [countSeqDiff, A325442, gapCount, countUpTo_zero]
  | succ n ih =>
    have ha := A325442_inS n
    have hc := A325442_consecutive n
    unfold gapCount at ih ⊢
    have hfalse :
        countUpTo (fun x => decide (gapAt x = d)) (A325442 (n + 1) - 1) =
        countUpTo (fun x => decide (gapAt x = d)) (A325442 n) := by
      apply countUpTo_range_false _ (by omega)
      intro z h1 h2
      have hg : gapAt z = 0 := by simp [gapAt_eval, hc.2.2 z h1 (by omega)]
      rw [hg]
      simp [show 0 ≠ d by omega]
    rw [hfalse, countUpTo_pred_succ _ ha.2]
    have hgap : gapAt (A325442 n) = A325532 n := by
      unfold gapAt
      rw [ha.1, ite_t (rfl : (true : Bool) = true)]
      rfl
    rw [hgap]
    change countSeqDiff d n + (if A325532 n = d then 1 else 0) =
           countUpTo (fun x => decide (gapAt x = d)) (A325442 n - 1) +
           (if decide (A325532 n = d) = true then 1 else 0)
    rw [ih]
    simp only [decide_eq_true_eq]

theorem countSeqDiff_sum (n : Nat) :
    countSeqDiff 1 n + countSeqDiff 2 n + countSeqDiff 3 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countSeqDiff]
    rcases kimberling_A325532_conjecture n with h | h | h
    · rw [h]
      simp
      omega
    · rw [h]
      simp
      omega
    · rw [h]
      simp
      omega

theorem A325532_freq_1 (n : Nat) :
    83 * countSeqDiff 1 n ≤ 34 * n + 21 * E23 (3 * n) + 67 * d2 (3 * n) + 200 * d3 (3 * n) + 646 ∧
    34 * n ≤ 83 * countSeqDiff 1 n + 21 * E23 (3 * n) + 67 * d2 (3 * n) + 200 * d3 (3 * n) + 646 := by
  let N := A325442 n - 1
  have hN : N ≤ 3 * n := by
    have := A325442_le n
    omega
  have h1 := countSeqDiff_eq_gapCount (d := 1) (by omega) n
  have htot := totalCount_at_A325442 n
  have ⟨_, _⟩ := gap1_density N
  have ⟨_, _⟩ := totalCount_density N
  have := E23_mono hN
  have := d2_mono hN
  have := d3_mono hN
  change countSeqDiff 1 n = gapCount 1 N at h1
  change totalCount N = n at htot
  omega

theorem A325532_freq_3 (n : Nat) :
    83 * countSeqDiff 3 n ≤ 12 * n + 21 * E23 (3 * n) + 4 * d2 (3 * n) + 12 * d3 (3 * n) + 370 ∧
    12 * n ≤ 83 * countSeqDiff 3 n + 21 * E23 (3 * n) + 4 * d2 (3 * n) + 12 * d3 (3 * n) + 370 := by
  let N := A325442 n - 1
  have hN : N ≤ 3 * n := by
    have := A325442_le n
    omega
  have h3 := countSeqDiff_eq_gapCount (d := 3) (by omega) n
  have htot := totalCount_at_A325442 n
  have ⟨_, _⟩ := gap3_density N
  have ⟨_, _⟩ := totalCount_density N
  have := E23_mono hN
  have := d2_mono hN
  have := d3_mono hN
  change countSeqDiff 3 n = gapCount 3 N at h3
  change totalCount N = n at htot
  omega

theorem A325532_freq_2 (n : Nat) :
    83 * countSeqDiff 2 n ≤ 37 * n + 42 * E23 (3 * n) + 71 * d2 (3 * n) + 212 * d3 (3 * n) + 1016 ∧
    37 * n ≤ 83 * countSeqDiff 2 n + 42 * E23 (3 * n) + 71 * d2 (3 * n) + 212 * d3 (3 * n) + 1016 := by
  have := countSeqDiff_sum n
  have ⟨_, _⟩ := A325532_freq_1 n
  have ⟨_, _⟩ := A325532_freq_3 n
  omega

#eval (List.range 25).map A325442
#eval (List.range 25).map A325532
#eval (List.range 20).map A325443
#eval (List.range 20).map A325533

#print axioms inS_iff_greedy
#print axioms inS_eq_closed
#print axioms kimberling_A325532_conjecture
#print axioms A325532_eq_1_inf
#print axioms A325532_eq_2_inf
#print axioms A325532_eq_3_inf
#print axioms A325533_in_1234
#print axioms A325533_eq_1_inf
#print axioms A325533_eq_2_inf
#print axioms A325533_eq_3_inf
#print axioms A325533_eq_4_inf
#print axioms evenCount_density
#print axioms oddCount_density
#print axioms totalCount_density
#print axioms A325532_freq_1
#print axioms A325532_freq_2
#print axioms A325532_freq_3

end A325442_Full