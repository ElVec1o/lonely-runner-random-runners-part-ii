import LRSpectrumFull.LonelyNPWindow
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.GCD.Basic

/-!
# RandomRunners.Schur: the exact loneliness of three speeds `{x, y, x+y}`

**Theorem D (internal report I, Lemma D1).**  For coprime positive integers `x, y`:
* `ML({x, y, x+y}) = 1/3` if `x ≡ y (mod 3)` (`schur_cong`);
* otherwise `ML({x, y, x+y}) = 1/3 - 1/(3P) = s/(3s+1)`, where `P = 3s+1` is the one of `x + 2y`,
  `2x + y` that is `≡ 1 (mod 3)` (`schur_P1`, `schur_P2`).
`schur_value` packages the three cases with the value `schurVal x y`; `schur_lt_third_iff` is the
paper's Lemma 13 (`lem:C1`): `ML < 1/3` iff `x ≢ y (mod 3)`.

Proof (all elementary, no certificate):
* upper bound `1/3` (`schur_le_third`): for any reals `α, β`, `min(‖α‖, ‖β‖, ‖α+β‖) ≤ 1/3`;
* upper bound `s/(3s+1)` (`schur_upper_P1`, `schur_core`): with `α = {tx}`, `β = {ty}` and
  `K = yα - xβ ∈ ℤ`, the superlevel set `{min ≥ δ}` is a triangle (or its reflection), on which the
  linear form `yα - xβ` ranges over `(y-x)/3 + (1 - 3δ)/3 · [-(2x+y), x+2y]`; integrality of `K` and
  `y - x ≡ 2 (mod 3)` force `(x + 2y)(1 - 3δ) ≥ 1`;
* lower bound: the explicit time `t = u s / (x + 2y)`, `u y ≡ 1 (mod x + 2y)` (Bezout), at which
  `tx, ty, t(x+y) ≡ (s+1)/P, s/P, (2s+1)/P (mod 1)`.

The case `P = 2x + y` follows from `P = x + 2y` by the symmetry `x ↔ y` (`isML_schur_swap`).

**Status.** UNCONDITIONAL.  Source of truth: internal report I Section 3, Lemma D1 (the
"Schur plane"); paper Lemma 13 (`lem:C1`) for the `1/3` dichotomy.

**Expected axioms.** `propext`, `Classical.choice`, `Quot.sound`.
-/

open Finset

namespace RandomRunners

open LonelyNP

/-! ### Unfolding `Lonely` on `{x, y, x+y}` -/

theorem lonely_schur_iff (x y : ℕ) (δ : ℝ) :
    Lonely {x, y, x + y} δ ↔
      ∃ t : ℝ, δ ≤ dist1 (t * x) ∧ δ ≤ dist1 (t * y) ∧ δ ≤ dist1 (t * x + t * y) := by
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ht x (by simp), ht y (by simp), ?_⟩
    have h := ht (x + y) (by simp)
    rwa [Nat.cast_add, mul_add] at h
  · rintro ⟨t, h1, h2, h3⟩
    refine ⟨t, fun v hv => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact h1
    · rcases Finset.mem_insert.1 hv with rfl | hv
      · exact h2
      · rw [Finset.mem_singleton.1 hv, Nat.cast_add, mul_add]
        exact h3

theorem lonely_schur_swap (x y : ℕ) (δ : ℝ) : Lonely {x, y, x + y} δ ↔ Lonely {y, x, y + x} δ := by
  rw [lonely_schur_iff, lonely_schur_iff]
  constructor
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, h2, h1, by rwa [add_comm]⟩
  · rintro ⟨t, h1, h2, h3⟩
    exact ⟨t, h2, h1, by rwa [add_comm]⟩

theorem isML_schur_swap (x y : ℕ) (M : ℝ) : IsML {x, y, x + y} M ↔ IsML {y, x, y + x} M := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(lonely_schur_swap x y M).1 h1, fun δ hδ h => h2 δ hδ ((lonely_schur_swap x y δ).2 h)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(lonely_schur_swap x y M).2 h1, fun δ hδ h => h2 δ hδ ((lonely_schur_swap x y δ).1 h)⟩

/-- The maximal loneliness is unique. -/
theorem isML_unique {V : Finset ℕ} {M M' : ℝ} (h : IsML V M) (h' : IsML V M') : M = M' := by
  rcases lt_trichotomy M M' with hl | he | hg
  · exact absurd h'.1 (h.2 M' hl)
  · exact he
  · exact absurd h.1 (h'.2 M hg)

/-! ### Small facts on `dist1` -/

lemma dist1_int_add (n : ℤ) (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) : dist1 ((n : ℝ) + z) = z := by
  rw [dist1_add_int_of_abs_le (z := z) n (by rw [abs_of_nonneg h0]; exact h1), abs_of_nonneg h0]

lemma dist1_int_add_one_sub (n : ℤ) (z : ℝ) (h0 : 0 ≤ z) (h1 : z ≤ 1 / 2) :
    dist1 ((n : ℝ) + (1 - z)) = z := by
  have e : (n : ℝ) + (1 - z) = ((n + 1 : ℤ) : ℝ) + (-z) := by push_cast; ring
  rw [e, dist1_add_int_of_abs_le (z := -z) (n + 1) (by rw [abs_neg, abs_of_nonneg h0]; exact h1),
    abs_neg, abs_of_nonneg h0]

/-- `s I ≤ ‖n + q I‖` when `(3s+1) I = 1` and `s ≤ q ≤ 2s+1`. -/
lemma dist_frac (n : ℤ) (s q I : ℝ) (hI : 0 < I) (hP : (3 * s + 1) * I = 1) (hs : 1 ≤ s)
    (h1 : s ≤ q) (h2 : q ≤ 2 * s + 1) : s * I ≤ dist1 ((n : ℝ) + q * I) := by
  have hq0 : 0 ≤ q * I := mul_nonneg (by linarith) hI.le
  have hq1 : q * I < 1 := by
    have h := mul_pos (show (0 : ℝ) < 3 * s + 1 - q by linarith) hI
    linarith
  rw [add_comm (n : ℝ), dist1_add_int, le_dist1_iff, Int.fract_eq_self.2 ⟨hq0, hq1⟩]
  constructor
  · exact mul_le_mul_of_nonneg_right h1 hI.le
  · have h := mul_le_mul_of_nonneg_right (show q + s ≤ 3 * s + 1 by linarith) hI.le
    linarith

/-! ### The universal bound `1/3` -/

/-- For all reals, `min(‖α‖, ‖β‖, ‖α+β‖) ≤ 1/3`. -/
theorem schur_le_third (α β δ : ℝ) (h1 : δ ≤ dist1 α) (h2 : δ ≤ dist1 β)
    (h3 : δ ≤ dist1 (α + β)) : δ ≤ 1 / 3 := by
  by_contra hc
  push_neg at hc
  obtain ⟨ha1, ha2⟩ := (le_dist1_iff δ α).1 h1
  obtain ⟨hb1, hb2⟩ := (le_dist1_iff δ β).1 h2
  have e : α + β = (Int.fract α + Int.fract β - 1) + ((⌊α⌋ + ⌊β⌋ + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [Int.floor_add_fract α, Int.floor_add_fract β]
  have hab : |Int.fract α + Int.fract β - 1| ≤ 1 - 2 * δ :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [e, dist1_add_int, dist1_of_abs_le (hab.trans (by linarith))] at h3
  linarith

/-! ### The congruent case: value `1/3` -/

/-- **Theorem D, congruent case.**  If `x ≡ y ≢ 0 (mod 3)` then `ML({x, y, x+y}) = 1/3`. -/
theorem schur_cong (x y : ℕ) (h3 : ¬ 3 ∣ x) (hxy : x % 3 = y % 3) :
    IsML {x, y, x + y} (1 / 3) := by
  refine ⟨?_, fun δ hδ hL => ?_⟩
  · rw [lonely_schur_iff]
    obtain ⟨a, ha⟩ : ∃ a, x = 3 * a + x % 3 := ⟨x / 3, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, y = 3 * b + x % 3 := ⟨y / 3, by omega⟩
    rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with h | h
    · rw [h] at ha hb
      refine ⟨1 / 3, ?_, ?_, ?_⟩
      · have e : (1 / 3 : ℝ) * x = ((a : ℤ) : ℝ) + 1 / 3 := by rw [ha]; push_cast; ring
        exact le_of_eq (by rw [e, dist1_int_add a (1 / 3) (by norm_num) (by norm_num)])
      · have e : (1 / 3 : ℝ) * y = ((b : ℤ) : ℝ) + 1 / 3 := by rw [hb]; push_cast; ring
        exact le_of_eq (by rw [e, dist1_int_add b (1 / 3) (by norm_num) (by norm_num)])
      · have e : (1 / 3 : ℝ) * x + 1 / 3 * y = (((a + b : ℕ) : ℤ) : ℝ) + (1 - 1 / 3) := by
          rw [ha, hb]; push_cast; ring
        exact le_of_eq (by rw [e, dist1_int_add_one_sub (a + b : ℕ) (1 / 3) (by norm_num) (by norm_num)])
    · rw [h] at ha hb
      refine ⟨1 / 3, ?_, ?_, ?_⟩
      · have e : (1 / 3 : ℝ) * x = ((a : ℤ) : ℝ) + (1 - 1 / 3) := by rw [ha]; push_cast; ring
        exact le_of_eq (by rw [e, dist1_int_add_one_sub a (1 / 3) (by norm_num) (by norm_num)])
      · have e : (1 / 3 : ℝ) * y = ((b : ℤ) : ℝ) + (1 - 1 / 3) := by rw [hb]; push_cast; ring
        exact le_of_eq (by rw [e, dist1_int_add_one_sub b (1 / 3) (by norm_num) (by norm_num)])
      · have e : (1 / 3 : ℝ) * x + 1 / 3 * y = (((a + b + 1 : ℕ) : ℤ) : ℝ) + 1 / 3 := by
          rw [ha, hb]; push_cast; ring
        exact le_of_eq (by rw [e, dist1_int_add (a + b + 1 : ℕ) (1 / 3) (by norm_num) (by norm_num)])
  · obtain ⟨t, h1, h2, h3'⟩ := (lonely_schur_iff x y δ).1 hL
    have := schur_le_third (t * x) (t * y) δ h1 h2 h3'
    linarith

/-! ### The non-congruent case: value `s/(3s+1)` -/

/-- The linear core of the upper bound: on the triangle `p, q ≥ 0`, `p + q ≤ ρ`, the form
`-(y-x)ρ + 3yp - 3xq` takes values in `[-(2x+y)ρ, (x+2y)ρ]`; if it equals `3m+1` with `m ∈ ℤ`
then `(x+2y)ρ ≥ 1`. -/
theorem schur_core (x y p q ρ : ℝ) (m : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ ρ) (hK : 3 * (m : ℝ) + 1 = -(y - x) * ρ + 3 * y * p - 3 * x * q) :
    1 ≤ (x + 2 * y) * ρ := by
  have hρ : 0 ≤ ρ := by linarith
  have h1 : y * p ≤ y * ρ := mul_le_mul_of_nonneg_left (by linarith) hy
  have h2 : 0 ≤ x * q := mul_nonneg hx hq
  have h3 : 0 ≤ y * p := mul_nonneg hy hp
  have h4 : x * q ≤ x * ρ := mul_le_mul_of_nonneg_left (by linarith) hx
  have h5 : 0 ≤ y * ρ := mul_nonneg hy hρ
  rcases le_or_gt 0 m with hm | hm
  · have hm' : (0 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    linarith

/-- **Upper bound, case `y - x ≡ 2 (mod 3)`.**  Every time `t` has
`min(‖tx‖, ‖ty‖, ‖t(x+y)‖) = δ` with `(x + 2y)(1 - 3δ) ≥ 1`. -/
theorem schur_upper_P1 (x y : ℕ) (j : ℤ) (hj : (y : ℤ) - x = 3 * j - 1) (t δ : ℝ)
    (h1 : δ ≤ dist1 (t * x)) (h2 : δ ≤ dist1 (t * y)) (h3 : δ ≤ dist1 (t * x + t * y)) :
    1 ≤ ((x : ℝ) + 2 * y) * (1 - 3 * δ) := by
  obtain ⟨ha1, ha2⟩ := (le_dist1_iff δ _).1 h1
  obtain ⟨hb1, hb2⟩ := (le_dist1_iff δ _).1 h2
  have hxr : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hyr : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have hjr : (y : ℝ) - x = 3 * (j : ℝ) - 1 := by exact_mod_cast hj
  have hK : (y : ℝ) * Int.fract (t * x) - (x : ℝ) * Int.fract (t * y)
      = (((x : ℤ) * ⌊t * y⌋ - (y : ℤ) * ⌊t * x⌋ : ℤ) : ℝ) := by
    rw [← Int.self_sub_floor (t * x), ← Int.self_sub_floor (t * y)]
    push_cast
    ring
  push_cast at hK
  have e : t * x + t * y
      = (Int.fract (t * x) + Int.fract (t * y)) + ((⌊t * x⌋ + ⌊t * y⌋ : ℤ) : ℝ) := by
    push_cast
    linarith [Int.floor_add_fract (t * x), Int.floor_add_fract (t * y)]
  rw [e, dist1_add_int, le_dist1_iff] at h3
  obtain ⟨hc1, hc2⟩ := h3
  have hf0 : 0 ≤ Int.fract (t * x) + Int.fract (t * y) := by
    linarith [Int.fract_nonneg (t * x), Int.fract_nonneg (t * y)]
  rcases lt_or_ge (Int.fract (t * x) + Int.fract (t * y)) 1 with hlt | hge
  · rw [Int.fract_eq_self.2 ⟨hf0, hlt⟩] at hc1 hc2
    apply schur_core (x : ℝ) y (Int.fract (t * x) - δ) (Int.fract (t * y) - δ) (1 - 3 * δ)
      ((x : ℤ) * ⌊t * y⌋ - (y : ℤ) * ⌊t * x⌋ - j) hxr hyr (by linarith) (by linarith)
      (by linarith)
    push_cast
    linarith
  · have hfr : Int.fract (Int.fract (t * x) + Int.fract (t * y))
        = Int.fract (t * x) + Int.fract (t * y) - 1 := by
      have h := fract_of_nat_le (y := Int.fract (t * x) + Int.fract (t * y)) 1
        (by push_cast; linarith)
        (by push_cast; linarith [Int.fract_lt_one (t * x), Int.fract_lt_one (t * y)])
      rw [h, Nat.cast_one]
    rw [hfr] at hc1 hc2
    apply schur_core (x : ℝ) y (1 - Int.fract (t * x) - δ) (1 - Int.fract (t * y) - δ) (1 - 3 * δ)
      (2 * j - ((x : ℤ) * ⌊t * y⌋ - (y : ℤ) * ⌊t * x⌋) - 1) hxr hyr (by linarith) (by linarith)
      (by linarith)
    push_cast
    linarith

/-- **Theorem D, case `x + 2y = 3s + 1`.**  For coprime positive `x, y`,
`ML({x, y, x+y}) = s/(3s+1)`. -/
theorem schur_P1 (x y s : ℕ) (hx : 0 < x) (hy : 0 < y) (hcop : Nat.Coprime x y)
    (hs : x + 2 * y = 3 * s + 1) : IsML {x, y, x + y} ((s : ℝ) / (3 * s + 1)) := by
  have hs1 : 1 ≤ s := by omega
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hPr : (x : ℝ) + 2 * y = 3 * s + 1 := by exact_mod_cast hs
  have hPpos : (0 : ℝ) < (x : ℝ) + 2 * y := by rw [hPr]; linarith
  refine ⟨?_, fun δ hδ hL => ?_⟩
  · -- lower bound: an explicit time
    have hcop' : IsCoprime (y : ℤ) ((x + 2 * y : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_add_mul_right_right y x 2).mpr hcop.symm)
    obtain ⟨u, w, huw⟩ := hcop'
    have e1 : (u : ℝ) * y + (w : ℝ) * ((x : ℝ) + 2 * y) = 1 := by exact_mod_cast huw
    obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ((x : ℝ) + 2 * y)⁻¹ := ⟨_, rfl⟩
    have hiP : ((x : ℝ) + 2 * y) * I = 1 := by rw [hI]; exact mul_inv_cancel₀ hPpos.ne'
    have hIpos : 0 < I := by rw [hI]; exact inv_pos.mpr hPpos
    have hP3 : (3 * (s : ℝ) + 1) * I = 1 := by rw [← hPr]; exact hiP
    have ey : (u : ℝ) * s * I * y = ((-(s : ℤ) * w : ℤ) : ℝ) + s * I := by
      push_cast
      linear_combination ((s : ℝ) * I) * e1 + (-((s : ℝ) * w)) * hiP
    have ex : (u : ℝ) * s * I * x = ((u * s + 2 * s * w - 1 : ℤ) : ℝ) + ((s : ℝ) + 1) * I := by
      push_cast
      linear_combination ((u : ℝ) * s + 2 * s * w - 1) * hiP + (-2 * (s : ℝ) * I) * e1 + I * hPr
    have exy : (u : ℝ) * s * I * x + (u : ℝ) * s * I * y
        = ((u * s + s * w - 1 : ℤ) : ℝ) + (2 * (s : ℝ) + 1) * I := by
      rw [ex, ey]
      push_cast
      ring
    have hval : (s : ℝ) / (3 * s + 1) = s * I := by rw [hI, ← hPr, div_eq_mul_inv]
    rw [hval, lonely_schur_iff]
    refine ⟨(u : ℝ) * s * I, ?_, ?_, ?_⟩
    · rw [ex]
      exact dist_frac _ (s : ℝ) ((s : ℝ) + 1) I hIpos hP3 hsr (by linarith) (by linarith)
    · rw [ey]
      exact dist_frac _ (s : ℝ) (s : ℝ) I hIpos hP3 hsr le_rfl (by linarith)
    · rw [exy]
      exact dist_frac _ (s : ℝ) (2 * (s : ℝ) + 1) I hIpos hP3 hsr (by linarith) le_rfl
  · -- upper bound
    obtain ⟨t, h1, h2, h3⟩ := (lonely_schur_iff x y δ).1 hL
    have hj : (y : ℤ) - x = 3 * (((y : ℤ) - x + 1) / 3) - 1 := by omega
    have key := schur_upper_P1 x y _ hj t δ h1 h2 h3
    rw [hPr] at key
    have hle : δ ≤ (s : ℝ) / (3 * s + 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    linarith

/-- **Theorem D, case `2x + y = 3s + 1`** (by the symmetry `x ↔ y`). -/
theorem schur_P2 (x y s : ℕ) (hx : 0 < x) (hy : 0 < y) (hcop : Nat.Coprime x y)
    (hs : 2 * x + y = 3 * s + 1) : IsML {x, y, x + y} ((s : ℝ) / (3 * s + 1)) :=
  (isML_schur_swap x y _).2 (schur_P1 y x s hy hx hcop.symm (by omega))

/-! ### Packaging -/

/-- The value of Theorem D. -/
noncomputable def schurVal (x y : ℕ) : ℝ :=
  if x % 3 = y % 3 then 1 / 3
  else if (x + 2 * y) % 3 = 1 then 1 / 3 - 1 / (3 * ((x : ℝ) + 2 * y))
  else 1 / 3 - 1 / (3 * (2 * (x : ℝ) + y))

lemma third_sub_eq (s : ℝ) (hs : 0 ≤ s) : (1 : ℝ) / 3 - 1 / (3 * (3 * s + 1)) = s / (3 * s + 1) := by
  have h1 : (3 * s + 1) ≠ 0 := ne_of_gt (by linarith)
  have h2 : (3 * (3 * s + 1)) ≠ 0 := ne_of_gt (by linarith)
  rw [div_sub_div _ _ (by norm_num : (3 : ℝ) ≠ 0) h2, div_eq_div_iff (mul_ne_zero (by norm_num : (3 : ℝ) ≠ 0) h2) h1]
  ring

/-- If `x ≢ y (mod 3)` then exactly one of `x + 2y`, `2x + y` is `≡ 1 (mod 3)`. -/
theorem schur_P_cases (x y : ℕ) (h : x % 3 ≠ y % 3) :
    ((x + 2 * y) % 3 = 1 ∧ (2 * x + y) % 3 ≠ 1) ∨ ((x + 2 * y) % 3 ≠ 1 ∧ (2 * x + y) % 3 = 1) := by
  omega

/-- **Theorem D** (internal report I Lemma D1).  For coprime positive integers `x, y`,
`ML({x, y, x+y}) = 1/3` if `x ≡ y (mod 3)` and `1/3 - 1/(3P)` otherwise, `P ∈ {x+2y, 2x+y}`,
`P ≡ 1 (mod 3)`. -/
theorem schur_value (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hcop : Nat.Coprime x y) :
    IsML {x, y, x + y} (schurVal x y) := by
  unfold schurVal
  split_ifs with h1 h2
  · refine schur_cong x y ?_ h1
    intro h3x
    have h3y : 3 ∣ y := by omega
    have hg : Nat.gcd x y = 1 := hcop
    have h33 := Nat.dvd_gcd h3x h3y
    rw [hg] at h33
    omega
  · obtain ⟨s, hs⟩ : ∃ s, x + 2 * y = 3 * s + 1 := ⟨(x + 2 * y) / 3, by omega⟩
    have hPr : (x : ℝ) + 2 * y = 3 * s + 1 := by exact_mod_cast hs
    rw [hPr, third_sub_eq (s : ℝ) (Nat.cast_nonneg s)]
    exact schur_P1 x y s hx hy hcop hs
  · obtain ⟨s, hs⟩ : ∃ s, 2 * x + y = 3 * s + 1 := ⟨(2 * x + y) / 3, by omega⟩
    have hPr : 2 * (x : ℝ) + y = 3 * s + 1 := by exact_mod_cast hs
    rw [hPr, third_sub_eq (s : ℝ) (Nat.cast_nonneg s)]
    exact schur_P2 x y s hx hy hcop hs

/-- **Paper Lemma 13 (`lem:C1`).**  For coprime positive `x, y` the maximal loneliness of
`{x, y, x+y}` is `< 1/3` exactly when `x ≢ y (mod 3)` (and it is always `≤ 1/3`). -/
theorem schur_lt_third_iff (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hcop : Nat.Coprime x y) {M : ℝ}
    (hM : IsML {x, y, x + y} M) : M < 1 / 3 ↔ x % 3 ≠ y % 3 := by
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  rw [isML_unique hM (schur_value x y hx hy hcop)]
  unfold schurVal
  split_ifs with h1 h2
  · constructor
    · intro h; exact absurd h (lt_irrefl _)
    · intro h; exact absurd h1 h
  · constructor
    · intro _; exact h1
    · intro _
      have : (0 : ℝ) < 1 / (3 * ((x : ℝ) + 2 * y)) := div_pos one_pos (by linarith)
      linarith
  · constructor
    · intro _; exact h1
    · intro _
      have : (0 : ℝ) < 1 / (3 * (2 * (x : ℝ) + y)) := div_pos one_pos (by linarith)
      linarith

theorem schur_le_third_ML (x y : ℕ) {M : ℝ} (hM : IsML {x, y, x + y} M) : M ≤ 1 / 3 := by
  obtain ⟨t, h1, h2, h3⟩ := (lonely_schur_iff x y M).1 hM.1
  exact schur_le_third (t * x) (t * y) M h1 h2 h3

end RandomRunners
