import LRSpectrumFull.LonelyNPWindow
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# RandomRunners.Hyperplane: the loneliness value of a hyperplane subtorus

For `k ∈ ℤⁿ` let `H_k = {x ∈ ℝⁿ : k · x ∈ ℤ}` (`OnHyp k x`).  Its image in `𝕋ⁿ` is the closed
subgroup `{k · x ≡ 0}`, which for PRIMITIVE `k` is the subtorus `T_{k⊥}` of the paper.  We prove
(`IsHypML k M`: `M` is the maximum over `H_k` of `min_i ‖x_i‖`):

* `hyp_even`: if `∑ kᵢ` is even (and `n ≥ 1`) the value is `1/2`;
* `hyp_odd`: if `∑ kᵢ` is odd the value is `1/2 - 1/(2|k|₁)`, i.e. `(|k|₁ - 1)/(2|k|₁)`
  (`half_sub_eq`);
* `hyp_upper_odd`: the upper bound in multiplied-out form `δ · 2|k|₁ ≤ |k|₁ - 1`;
* `lonely_le_hyp`, `isML_le_hyp`: the orbit consequence.  If `v₁,…,vₙ ∈ V` (positive integers) satisfy
  `∑ kᵢ vᵢ = 0` with `∑ kᵢ` odd, then every `δ` with `Lonely V δ` has `δ ≤ 1/2 - 1/(2|k|₁)`, and so
  does the maximal loneliness of `V`.

Neither primitivity nor `k ≠ ±eᵢ` is needed for the statement on `H_k` (for `k = ±eᵢ` the odd value
is `0`, which is correct).  The identification `H_k / ℤⁿ = T_{k⊥}` for primitive `k` (connectedness)
is NOT formalised; see README_LEAN.md.

**Status.** UNCONDITIONAL.  Source of truth: released paper "Rates for random lonely runners",
Lemma 9 (`lem:hyper`) and its proof (the substitution `xᵢ = 1/2 + yᵢ`).

**Expected axioms.** `propext`, `Classical.choice`, `Quot.sound`.
-/

open Finset

namespace RandomRunners

open LonelyNP

/-- `x ∈ ℝⁿ` lies on `H_k = {x : k · x ∈ ℤ}`. -/
def OnHyp {n : ℕ} (k : Fin n → ℤ) (x : Fin n → ℝ) : Prop :=
  ∃ m : ℤ, ∑ i, (k i : ℝ) * x i = m

/-- `M` is the maximal loneliness on `H_k`: attained, and no `δ > M` is attained. -/
def IsHypML {n : ℕ} (k : Fin n → ℤ) (M : ℝ) : Prop :=
  (∃ x : Fin n → ℝ, OnHyp k x ∧ ∀ i, M ≤ dist1 (x i)) ∧
    ∀ δ : ℝ, M < δ → ¬ ∃ x : Fin n → ℝ, OnHyp k x ∧ ∀ i, δ ≤ dist1 (x i)

/-! ### Small facts on `dist1` -/

lemma dist1_half : dist1 (1 / 2 : ℝ) = 1 / 2 := by
  rw [dist1_of_abs_le (abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)).le,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

lemma dist1_half_sub (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) : dist1 (1 / 2 - r) = 1 / 2 - r := by
  rw [dist1_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩), abs_of_nonneg (by linarith)]

lemma dist1_half_add (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) : dist1 (1 / 2 + r) = 1 / 2 - r := by
  have e : (1 / 2 + r : ℝ) = -(1 / 2 - r) + ((1 : ℤ) : ℝ) := by push_cast; ring
  rw [e, dist1_add_int, dist1_neg, dist1_half_sub r h0 h1]

/-- `δ ≤ ‖x‖` forces the fractional part of `x` into `[δ, 1-δ]`, i.e. `|{x} - 1/2| ≤ 1/2 - δ`. -/
lemma frac_bounds {δ x : ℝ} (h : δ ≤ dist1 x) : |Int.fract x - 1 / 2| ≤ 1 / 2 - δ := by
  obtain ⟨h1, h2⟩ := (le_dist1_iff δ x).1 h
  rw [abs_le]
  constructor <;> linarith

/-- A half-integer has absolute value at least `1/2`. -/
lemma half_int_le_abs (z : ℤ) : (1 : ℝ) / 2 ≤ |(z : ℝ) - 1 / 2| := by
  rcases le_or_gt 1 z with hz | hz
  · have h1 : (1 : ℝ) ≤ z := by exact_mod_cast hz
    linarith [le_abs_self ((z : ℝ) - 1 / 2)]
  · have h1 : (z : ℝ) ≤ 0 := by exact_mod_cast (show z ≤ 0 by omega)
    linarith [neg_abs_le ((z : ℝ) - 1 / 2)]

/-- An odd coordinate sum forces `|k|₁ ≥ 1`. -/
lemma l1_ge_one_of_odd {n : ℕ} (k : Fin n → ℤ) (hodd : Odd (∑ i, k i)) :
    1 ≤ ∑ i, |(k i : ℝ)| := by
  obtain ⟨j, hj⟩ := hodd
  have h1 : |((∑ i, k i : ℤ) : ℝ)| ≤ ∑ i, |(k i : ℝ)| := by
    rw [Int.cast_sum]; exact Finset.abs_sum_le_sum_abs _ _
  rw [hj] at h1
  have h2 : (1 : ℝ) ≤ |((2 * j + 1 : ℤ) : ℝ)| := by
    push_cast
    rcases le_or_gt 0 j with h | h
    · have h' : (0 : ℝ) ≤ j := by exact_mod_cast h
      linarith [le_abs_self (2 * (j : ℝ) + 1)]
    · have h' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      linarith [neg_abs_le (2 * (j : ℝ) + 1)]
  linarith

/-- Turning `δ · 2L ≤ L - 1` into `δ ≤ 1/2 - 1/(2L)`. -/
lemma le_half_sub_of_mul (L δ : ℝ) (hL : 1 ≤ L) (h : δ * (2 * L) ≤ L - 1) :
    δ ≤ 1 / 2 - 1 / (2 * L) := by
  by_contra hc
  push_neg at hc
  have hL2 : (0 : ℝ) < 2 * L := by linarith
  have hmul : 1 / (2 * L) * (2 * L) = 1 := one_div_mul_cancel (ne_of_gt hL2)
  have h3 := mul_lt_mul_of_pos_right hc hL2
  linarith

/-- The two forms of the odd value. -/
lemma half_sub_eq (L : ℝ) (hL : 0 < L) : 1 / 2 - 1 / (2 * L) = (L - 1) / (2 * L) := by
  have hL2 : (2 * L) ≠ 0 := ne_of_gt (by linarith)
  have hmul : 1 / (2 * L) * (2 * L) = 1 := one_div_mul_cancel hL2
  rw [eq_div_iff hL2]
  linarith

/-! ### The odd case -/

/-- **Upper bound, odd case.**  On `H_k` with `∑ kᵢ` odd, `min_i ‖xᵢ‖ ≥ δ` forces
`δ · 2|k|₁ ≤ |k|₁ - 1`. -/
theorem hyp_upper_odd {n : ℕ} (k : Fin n → ℤ) (hodd : Odd (∑ i, k i)) (x : Fin n → ℝ)
    (hx : OnHyp k x) (δ : ℝ) (hδ : ∀ i, δ ≤ dist1 (x i)) :
    δ * (2 * ∑ i, |(k i : ℝ)|) ≤ (∑ i, |(k i : ℝ)|) - 1 := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨j, hj⟩ := hodd
  have h1 : ∀ i, (k i : ℝ) * Int.fract (x i) = (k i : ℝ) * x i - ((k i * ⌊x i⌋ : ℤ) : ℝ) := by
    intro i
    rw [← Int.self_sub_floor]
    push_cast
    ring
  have hF : ∑ i, (k i : ℝ) * Int.fract (x i) = ((m - ∑ i, k i * ⌊x i⌋ : ℤ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib, hm, Int.cast_sub,
      Int.cast_sum]
  have hS : ((∑ i, k i : ℤ) : ℝ) = ∑ i, (k i : ℝ) := Int.cast_sum _ _
  have hshift : ∑ i, (k i : ℝ) * (Int.fract (x i) - 1 / 2)
      = ∑ i, (k i : ℝ) * Int.fract (x i) - (∑ i, (k i : ℝ)) * (1 / 2) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hval : ∑ i, (k i : ℝ) * (Int.fract (x i) - 1 / 2)
      = (((m - ∑ i, k i * ⌊x i⌋) - j : ℤ) : ℝ) - 1 / 2 := by
    rw [hshift, hF, ← hS, hj]
    push_cast
    ring
  have hbd : |∑ i, (k i : ℝ) * (Int.fract (x i) - 1 / 2)| ≤ (∑ i, |(k i : ℝ)|) * (1 / 2 - δ) := by
    calc |∑ i, (k i : ℝ) * (Int.fract (x i) - 1 / 2)|
        ≤ ∑ i, |(k i : ℝ) * (Int.fract (x i) - 1 / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |(k i : ℝ)| * (1 / 2 - δ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (frac_bounds (hδ i)) (abs_nonneg _)
      _ = (∑ i, |(k i : ℝ)|) * (1 / 2 - δ) := by rw [Finset.sum_mul]
  have hhalf := half_int_le_abs ((m - ∑ i, k i * ⌊x i⌋) - j)
  rw [← hval] at hhalf
  linarith

/-- **Lower bound, odd case.**  The point `xᵢ = 1/2 + sign(kᵢ)/(2|k|₁)` lies on `H_k` and has
all coordinates at distance `1/2 - 1/(2|k|₁)` from `ℤ`. -/
theorem hyp_lower_odd {n : ℕ} (k : Fin n → ℤ) (hodd : Odd (∑ i, k i)) :
    ∃ x : Fin n → ℝ, OnHyp k x ∧ ∀ i, 1 / 2 - 1 / (2 * ∑ j, |(k j : ℝ)|) ≤ dist1 (x i) := by
  have hL1 := l1_ge_one_of_odd k hodd
  obtain ⟨j, hj⟩ := hodd
  have hL0 : (0 : ℝ) < 2 * ∑ j, |(k j : ℝ)| := by linarith
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (2 * ∑ j, |(k j : ℝ)|) := ⟨_, rfl⟩
  rw [← hr]
  have hmul : r * (2 * ∑ j, |(k j : ℝ)|) = 1 := by rw [hr]; exact one_div_mul_cancel hL0.ne'
  have hr0 : 0 ≤ r := by rw [hr]; exact le_of_lt (one_div_pos.mpr hL0)
  have hr1 : r ≤ 1 / 2 := by
    rw [hr]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hterm : ∀ i, (k i : ℝ) * (if 0 ≤ k i then 1 / 2 + r else 1 / 2 - r)
      = (k i : ℝ) * (1 / 2) + r * |(k i : ℝ)| := by
    intro i
    by_cases h : 0 ≤ k i
    · have h' : (0 : ℝ) ≤ k i := by exact_mod_cast h
      rw [if_pos h, abs_of_nonneg h']
      ring
    · have h' : (k i : ℝ) < 0 := by exact_mod_cast (not_le.1 h)
      rw [if_neg h, abs_of_neg h']
      ring
  refine ⟨fun i => if 0 ≤ k i then 1 / 2 + r else 1 / 2 - r, ⟨j + 1, ?_⟩, fun i => ?_⟩
  · show ∑ i, (k i : ℝ) * (if 0 ≤ k i then 1 / 2 + r else 1 / 2 - r) = ((j + 1 : ℤ) : ℝ)
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, ← Int.cast_sum, hj]
    push_cast
    linarith
  · show 1 / 2 - r ≤ dist1 (if 0 ≤ k i then 1 / 2 + r else 1 / 2 - r)
    by_cases h : 0 ≤ k i
    · rw [if_pos h]
      exact le_of_eq (dist1_half_add r hr0 hr1).symm
    · rw [if_neg h]
      exact le_of_eq (dist1_half_sub r hr0 hr1).symm

/-- **Hyperplane value, odd case** (paper Lemma 9, odd branch). -/
theorem hyp_odd {n : ℕ} (k : Fin n → ℤ) (hodd : Odd (∑ i, k i)) :
    IsHypML k (1 / 2 - 1 / (2 * ∑ i, |(k i : ℝ)|)) := by
  refine ⟨hyp_lower_odd k hodd, ?_⟩
  rintro δ hδ ⟨x, hx, hxδ⟩
  have h1 := hyp_upper_odd k hodd x hx δ hxδ
  have h2 := le_half_sub_of_mul (∑ i, |(k i : ℝ)|) δ (l1_ge_one_of_odd k hodd) h1
  linarith

/-! ### The even case -/

/-- **Hyperplane value, even case** (paper Lemma 9, even branch). -/
theorem hyp_even {n : ℕ} (hn : 0 < n) (k : Fin n → ℤ) (heven : Even (∑ i, k i)) :
    IsHypML k (1 / 2) := by
  obtain ⟨r, hr⟩ := heven
  refine ⟨⟨fun _ => 1 / 2, ⟨r, ?_⟩, fun i => ?_⟩, ?_⟩
  · show ∑ i, (k i : ℝ) * (1 / 2) = (r : ℝ)
    rw [← Finset.sum_mul, ← Int.cast_sum, hr]
    push_cast
    ring
  · show (1 : ℝ) / 2 ≤ dist1 (1 / 2)
    exact le_of_eq dist1_half.symm
  · rintro δ hδ ⟨x, -, hx⟩
    obtain ⟨h1, h2⟩ := (le_dist1_iff δ _).1 (hx ⟨0, hn⟩)
    linarith

/-! ### Orbits in a hyperplane -/

/-- The orbit `t ↦ t v` of an integer vector `v` with `k · v = 0` stays in `H_k`. -/
theorem orbit_onHyp {n : ℕ} (k : Fin n → ℤ) (v : Fin n → ℕ) (hk : ∑ i, k i * (v i : ℤ) = 0)
    (t : ℝ) : OnHyp k (fun i => t * v i) := by
  refine ⟨0, ?_⟩
  show ∑ i, (k i : ℝ) * (t * v i) = ((0 : ℤ) : ℝ)
  have h : ∑ i, (k i : ℝ) * (t * v i) = t * ((∑ i, k i * (v i : ℤ) : ℤ) : ℝ) := by
    rw [Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [h, hk]
  simp

/-- **Orbit bound.**  If `v₁,…,vₙ ∈ V` satisfy `∑ kᵢ vᵢ = 0` with `∑ kᵢ` odd, then `Lonely V δ`
forces `δ ≤ 1/2 - 1/(2|k|₁)`. -/
theorem lonely_le_hyp {n : ℕ} (V : Finset ℕ) (v : Fin n → ℕ) (hv : ∀ i, v i ∈ V) (k : Fin n → ℤ)
    (hk : ∑ i, k i * (v i : ℤ) = 0) (hodd : Odd (∑ i, k i)) {δ : ℝ} (hL : Lonely V δ) :
    δ ≤ 1 / 2 - 1 / (2 * ∑ i, |(k i : ℝ)|) := by
  obtain ⟨t, ht⟩ := hL
  have h := hyp_upper_odd k hodd _ (orbit_onHyp k v hk t) δ (fun i => ht (v i) (hv i))
  exact le_half_sub_of_mul _ δ (l1_ge_one_of_odd k hodd) h

/-- The same bound for the maximal loneliness. -/
theorem isML_le_hyp {n : ℕ} (V : Finset ℕ) (v : Fin n → ℕ) (hv : ∀ i, v i ∈ V) (k : Fin n → ℤ)
    (hk : ∑ i, k i * (v i : ℤ) = 0) (hodd : Odd (∑ i, k i)) {M : ℝ} (hM : IsML V M) :
    M ≤ 1 / 2 - 1 / (2 * ∑ i, |(k i : ℝ)|) :=
  lonely_le_hyp V v hv k hk hodd hM.1

end RandomRunners
