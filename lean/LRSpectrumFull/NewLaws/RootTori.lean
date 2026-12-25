import LRSpectrumFull.NewLaws.Basic

/-!
# NewLaws.RootTori: maximiser sets and the deficiency criterion for the B2 and G2 root tori

**status: statement from an AI theory report (theory report 1), referee-checked by an AI referee (internal referee report T1: CORRECT), NOT human-reviewed; a successful compile settles correctness of THIS formal statement only.**
Source: internal theory report 1 Section 2.6, Theorem RT (a), (b).  The VALUES
`Λ(T_Φ) = 1/h` are already in Lean (`ObsRootTorus.torusML_A2/B2/G2`, built); the A2 criterion is
`RandomRunners.schur_lt_third_iff` (uncompiled).  New here:

* `b2_superlevel`, `g2_superlevel`: every point of the closed superlevel set `{F ≥ 1/h}` of the
  root torus has both coordinates in `(1/h)ℤ` (so the maximiser set is a set of `h`-torsion
  points), by cell analysis as in `ObsRootTorus`.
* `b2_lonely_iff`, `g2_lonely_iff` (Theorem RT(b), the criterion): for coprime `a, b`, the speed set
  `Φ⁺(a,b)` (B2: `{a, b, a+b, 2a+b}`; G2: `{a, b, a+b, 2a+b, 3a+b, 3a+2b}`) has `ML ≥ 1/h` iff some
  integer `C` has `h ∤ C v` for every speed `v`, i.e. iff a grid time `C/h` is good.  Since the right
  side depends only on `(a, b) mod h`, the deficiency proportion is a residue count; the counts
  `θ = 2/3` (B2) and `1/2` (G2) are checked in `RootToriCounts`.

Expected axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Finset

namespace LRSpectrumFull.NewLaws

open LonelyNP

/-- Non-strict floor-cell lemma (pattern of `ObsRootTorus.nd_gt_cell`). -/
lemma cell_ge (z c : ℝ) (N : ℕ) (h0 : 0 ≤ z) (hN : z < N) (h : c ≤ dist1 z) :
    ∃ n : ℕ, n < N ∧ (n : ℝ) + c ≤ z ∧ z ≤ n + 1 - c := by
  have hf := Int.floor_add_fract z
  have hc := (le_dist1_iff c z).1 h
  have hfr0 := Int.fract_nonneg z
  have hfl0 : 0 ≤ ⌊z⌋ := Int.floor_nonneg.mpr h0
  have hflN : ⌊z⌋ < (N : ℤ) := by
    have : (⌊z⌋ : ℝ) < N := by linarith
    exact_mod_cast this
  have e : ((⌊z⌋.toNat : ℕ) : ℝ) = (⌊z⌋ : ℝ) := by
    have : ((⌊z⌋.toNat : ℕ) : ℤ) = ⌊z⌋ := Int.toNat_of_nonneg hfl0
    exact_mod_cast this
  refine ⟨⌊z⌋.toNat, by omega, ?_, ?_⟩
  · rw [e]; linarith [hc.1]
  · rw [e]; linarith [hc.2]

/-- Integer shift for a form `p a + q b`. -/
lemma shift2 (t : ℝ) (a b p q : ℕ) :
    dist1 (t * ((p * a + q * b : ℕ) : ℝ)) = dist1 (p * Int.fract (t * a) + q * Int.fract (t * b)) := by
  have ha := Int.floor_add_fract (t * a)
  have hb := Int.floor_add_fract (t * b)
  have e : t * ((p * a + q * b : ℕ) : ℝ) =
      (p * Int.fract (t * a) + q * Int.fract (t * b)) + ((p * ⌊t * a⌋ + q * ⌊t * b⌋ : ℤ) : ℝ) := by
    push_cast
    linear_combination (-(p : ℝ)) * ha + (-(q : ℝ)) * hb
  rw [e, dist1_add_int]

/-- From `h·frac(y) ∈ ℤ` to `h·y ∈ ℤ`. -/
lemma int_of_fract (y : ℝ) (h : ℕ) (hk : ∃ k : ℤ, (h : ℝ) * Int.fract y = k) :
    ∃ A : ℤ, (h : ℝ) * y = A := by
  obtain ⟨k, hk⟩ := hk
  refine ⟨h * ⌊y⌋ + k, ?_⟩
  have := Int.floor_add_fract y
  push_cast
  linear_combination (-(h : ℝ)) * this + hk

/-- Bezout: `h t a, h t b ∈ ℤ` and `gcd(a,b) = 1` give `h t ∈ ℤ`. -/
lemma int_time_of_coords (t : ℝ) (a b h : ℕ) (hcop : Nat.Coprime a b)
    (hA : ∃ A : ℤ, (h : ℝ) * (t * a) = A) (hB : ∃ B : ℤ, (h : ℝ) * (t * b) = B) :
    ∃ C : ℤ, (h : ℝ) * t = C := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨B, hB⟩ := hB
  have hg := Nat.gcd_eq_gcd_ab a b
  rw [Nat.Coprime.gcd_eq_one hcop] at hg
  have hg' : (1 : ℝ) = a * (Nat.gcdA a b : ℝ) + b * (Nat.gcdB a b : ℝ) := by exact_mod_cast hg
  refine ⟨A * Nat.gcdA a b + B * Nat.gcdB a b, ?_⟩
  push_cast
  rw [← hA, ← hB]
  linear_combination ((h : ℝ) * t) * hg'

lemma disj_to_int {X : ℝ} {h : ℕ} (hX : ∃ i : ℕ, i < h ∧ (h : ℝ) * X = i) :
    ∃ k : ℤ, (h : ℝ) * X = k := by
  obtain ⟨i, -, hi⟩ := hX
  exact ⟨i, by exact_mod_cast hi⟩

/-! ### B2 -/

theorem b2_superlevel (X Y : ℝ) (hX0 : 0 ≤ X) (hX1 : X < 1) (hY0 : 0 ≤ Y) (hY1 : Y < 1)
    (h1 : 1 / 4 ≤ dist1 X) (h2 : 1 / 4 ≤ dist1 Y) (h3 : 1 / 4 ≤ dist1 (X + Y))
    (h4 : 1 / 4 ≤ dist1 (2 * X + Y)) :
    (4 * X = 1 ∨ 4 * X = 2 ∨ 4 * X = 3) ∧ (4 * Y = 1 ∨ 4 * Y = 2 ∨ 4 * Y = 3) := by
  obtain ⟨n1, hn1, a1, b1⟩ := cell_ge X (1 / 4) 1 hX0 (by push_cast; linarith) h1
  obtain ⟨n2, hn2, a2, b2⟩ := cell_ge Y (1 / 4) 1 hY0 (by push_cast; linarith) h2
  obtain ⟨n3, hn3, a3, b3⟩ := cell_ge (X + Y) (1 / 4) 2 (by linarith) (by push_cast; linarith) h3
  obtain ⟨n4, hn4, a4, b4⟩ := cell_ge (2 * X + Y) (1 / 4) 3 (by linarith) (by push_cast; linarith) h4
  interval_cases n1 <;> interval_cases n2 <;> interval_cases n3 <;> interval_cases n4 <;>
    (push_cast at *
     first
      | (exfalso; linarith)
      | (refine ⟨?_, ?_⟩ <;>
          first
            | (left; linarith)
            | (right; left; linarith)
            | (right; right; linarith)))

def b2Set (a b : ℕ) : Finset ℕ := {a, b, a + b, 2 * a + b}

/-- **Theorem RT(b) for B2.** -/
theorem b2_lonely_iff (a b : ℕ) (hcop : Nat.Coprime a b) :
    Lonely (b2Set a b) (1 / 4) ↔ ∃ C : ℤ, ∀ v ∈ b2Set a b, ¬ (4 : ℤ) ∣ C * v := by
  constructor
  · rintro ⟨t, ht⟩
    have hA := ht a (by simp [b2Set])
    have hB := ht b (by simp [b2Set])
    have hAB := ht (a + b) (by simp [b2Set])
    have h2AB := ht (2 * a + b) (by simp [b2Set])
    rw [dist1_eq_fract] at hA hB
    have e1 := shift2 t a b 1 1
    have e2 := shift2 t a b 2 1
    simp only [one_mul, Nat.cast_one, Nat.cast_ofNat] at e1 e2
    rw [e1] at hAB
    rw [e2] at h2AB
    obtain ⟨hx, hy⟩ := b2_superlevel _ _ (Int.fract_nonneg _) (Int.fract_lt_one _)
      (Int.fract_nonneg _) (Int.fract_lt_one _) hA hB hAB h2AB
    have hXk : ∃ k : ℤ, ((4 : ℕ) : ℝ) * Int.fract (t * a) = k := by
      rcases hx with h | h | h
      · exact ⟨1, by push_cast; linarith⟩
      · exact ⟨2, by push_cast; linarith⟩
      · exact ⟨3, by push_cast; linarith⟩
    have hYk : ∃ k : ℤ, ((4 : ℕ) : ℝ) * Int.fract (t * b) = k := by
      rcases hy with h | h | h
      · exact ⟨1, by push_cast; linarith⟩
      · exact ⟨2, by push_cast; linarith⟩
      · exact ⟨3, by push_cast; linarith⟩
    obtain ⟨C, hC⟩ := int_time_of_coords t a b 4 hcop (int_of_fract _ 4 hXk) (int_of_fract _ 4 hYk)
    refine ⟨C, fun v hv => ?_⟩
    have := not_dvd_of_good t (1 / 4) 4 (by norm_num) C hC v (by norm_num) (ht v hv)
    exact_mod_cast this
  · rintro ⟨C, hC⟩
    have := lonely_of_int_grid (b2Set a b) 4 (by norm_num) C (fun v hv => by exact_mod_cast hC v hv)
    convert this using 2 <;> norm_num

/-! ### G2 -/

set_option maxHeartbeats 4000000 in
theorem g2_superlevel (X Y : ℝ) (hX0 : 0 ≤ X) (hX1 : X < 1) (hY0 : 0 ≤ Y) (hY1 : Y < 1)
    (h1 : 1 / 6 ≤ dist1 X) (h2 : 1 / 6 ≤ dist1 Y) (h3 : 1 / 6 ≤ dist1 (X + Y))
    (h4 : 1 / 6 ≤ dist1 (2 * X + Y)) (h5 : 1 / 6 ≤ dist1 (3 * X + Y))
    (h6 : 1 / 6 ≤ dist1 (3 * X + 2 * Y)) :
    (∃ i : ℕ, i < 6 ∧ 6 * X = i) ∧ (∃ i : ℕ, i < 6 ∧ 6 * Y = i) := by
  obtain ⟨n1, hn1, a1, b1⟩ := cell_ge X (1 / 6) 1 hX0 (by push_cast; linarith) h1
  obtain ⟨n2, hn2, a2, b2⟩ := cell_ge Y (1 / 6) 1 hY0 (by push_cast; linarith) h2
  obtain ⟨n3, hn3, a3, b3⟩ := cell_ge (X + Y) (1 / 6) 2 (by linarith) (by push_cast; linarith) h3
  obtain ⟨n4, hn4, a4, b4⟩ := cell_ge (2 * X + Y) (1 / 6) 3 (by linarith) (by push_cast; linarith) h4
  obtain ⟨n5, hn5, a5, b5⟩ := cell_ge (3 * X + Y) (1 / 6) 4 (by linarith) (by push_cast; linarith) h5
  obtain ⟨n6, hn6, a6, b6⟩ :=
    cell_ge (3 * X + 2 * Y) (1 / 6) 5 (by linarith) (by push_cast; linarith) h6
  interval_cases n1 <;> interval_cases n2 <;> interval_cases n3 <;> interval_cases n4 <;>
    interval_cases n5 <;> interval_cases n6 <;>
    (push_cast at *
     first
      | (exfalso; linarith)
      | (refine ⟨?_, ?_⟩ <;>
          first
            | exact ⟨1, by norm_num, by push_cast; linarith⟩
            | exact ⟨2, by norm_num, by push_cast; linarith⟩
            | exact ⟨3, by norm_num, by push_cast; linarith⟩
            | exact ⟨4, by norm_num, by push_cast; linarith⟩
            | exact ⟨5, by norm_num, by push_cast; linarith⟩))

def g2Set (a b : ℕ) : Finset ℕ := {a, b, a + b, 2 * a + b, 3 * a + b, 3 * a + 2 * b}

/-- **Theorem RT(b) for G2.** -/
theorem g2_lonely_iff (a b : ℕ) (hcop : Nat.Coprime a b) :
    Lonely (g2Set a b) (1 / 6) ↔ ∃ C : ℤ, ∀ v ∈ g2Set a b, ¬ (6 : ℤ) ∣ C * v := by
  constructor
  · rintro ⟨t, ht⟩
    have hA := ht a (by simp [g2Set])
    have hB := ht b (by simp [g2Set])
    have h3 := ht (a + b) (by simp [g2Set])
    have h4 := ht (2 * a + b) (by simp [g2Set])
    have h5 := ht (3 * a + b) (by simp [g2Set])
    have h6 := ht (3 * a + 2 * b) (by simp [g2Set])
    rw [dist1_eq_fract] at hA hB
    have e3 := shift2 t a b 1 1
    have e4 := shift2 t a b 2 1
    have e5 := shift2 t a b 3 1
    have e6 := shift2 t a b 3 2
    simp only [one_mul, Nat.cast_one, Nat.cast_ofNat] at e3 e4 e5 e6
    rw [e3] at h3
    rw [e4] at h4
    rw [e5] at h5
    rw [e6] at h6
    obtain ⟨hx, hy⟩ := g2_superlevel _ _ (Int.fract_nonneg _) (Int.fract_lt_one _)
      (Int.fract_nonneg _) (Int.fract_lt_one _) hA hB h3 h4 h5 h6
    have hx' : ∃ i : ℕ, i < (6 : ℕ) ∧ ((6 : ℕ) : ℝ) * Int.fract (t * a) = i := by
      obtain ⟨i, hi, he⟩ := hx; exact ⟨i, hi, by push_cast; linarith⟩
    have hy' : ∃ i : ℕ, i < (6 : ℕ) ∧ ((6 : ℕ) : ℝ) * Int.fract (t * b) = i := by
      obtain ⟨i, hi, he⟩ := hy; exact ⟨i, hi, by push_cast; linarith⟩
    obtain ⟨C, hC⟩ := int_time_of_coords t a b 6 hcop (int_of_fract _ 6 (disj_to_int hx'))
      (int_of_fract _ 6 (disj_to_int hy'))
    refine ⟨C, fun v hv => ?_⟩
    have := not_dvd_of_good t (1 / 6) 6 (by norm_num) C hC v (by norm_num) (ht v hv)
    exact_mod_cast this
  · rintro ⟨C, hC⟩
    have := lonely_of_int_grid (g2Set a b) 6 (by norm_num) C (fun v hv => by exact_mod_cast hC v hv)
    convert this using 2 <;> norm_num

end LRSpectrumFull.NewLaws
