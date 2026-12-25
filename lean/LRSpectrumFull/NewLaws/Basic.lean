import LRSpectrumFull.LonelyNPWindow

/-!
# NewLaws.Basic: small tools over `LonelyNP` (grid witnesses, decompositions, monotonicity)

Status: UNCONDITIONAL helper lemmas.  Language: `LonelyNP.Lonely V δ`,
`LonelyNP.IsML V M`, `LonelyNP.dist1` (all built, `LonelyNP.lean`, `LonelyNPWindow.lean`).

* `dist1_le_abs`, `le_abs_sub_int`: `‖z‖ ≤ |z|` and `δ ≤ ‖z‖ → δ ≤ |z - m|`.
* `le_dist1_of_decomp`: if `t v = m + R/D` with `B ≤ R`, `R + B ≤ D`, `0 ≤ B`, then `B/D ≤ ‖t v‖`.
* `lonely_of_grid`: the time `c/q` is `b/q`-good when every `c v mod q` lies in `[b, q-b]`.
* `lonely_mono`, `lonely_anti`, `lonely_trivial`, `not_lonely_insert_of_isML`, `isML_insert_le`.

Expected axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open Finset

namespace LRSpectrumFull.NewLaws

open LonelyNP

lemma dist1_le_abs (z : ℝ) : dist1 z ≤ |z| := by
  have h := round_le z 0
  unfold dist1
  simpa using h

lemma le_abs_sub_int {δ z : ℝ} (h : δ ≤ dist1 z) (m : ℤ) : δ ≤ |z - m| := by
  unfold dist1 at h
  exact le_trans h (round_le z m)

/-- Decomposition criterion: `t v = m + R/D` with `R ∈ [B, D-B]` gives `B/D ≤ ‖t v‖`. -/
lemma le_dist1_of_decomp {x D B R : ℝ} (m : ℤ) (hD : 0 < D) (he : x = m + R / D)
    (h1 : B ≤ R) (h2 : R + B ≤ D) (hB : 0 ≤ B) : B / D ≤ dist1 x := by
  rw [he, add_comm, dist1_add_int]
  rcases eq_or_lt_of_le hB with h0 | hBpos
  · rw [← h0, zero_div]; exact dist1_nonneg _
  · have hR0 : 0 ≤ R := le_trans hB h1
    have hRD : R < D := by linarith
    have hfr : Int.fract (R / D) = R / D :=
      Int.fract_eq_self.2 ⟨div_nonneg hR0 hD.le, by rw [div_lt_one hD]; exact hRD⟩
    rw [le_dist1_iff, hfr]
    constructor
    · exact div_le_div_of_nonneg_right h1 hD.le
    · have e1 : R / D + B / D = (R + B) / D := by ring
      have e2 : (R + B) / D ≤ 1 := (div_le_one hD).2 h2
      linarith

/-- The time `t = c/q` written as an integer plus a residue fraction. -/
lemma grid_decomp (q c v : ℕ) (hq : 0 < q) :
    ((c : ℝ) / q) * v = (((c * v) / q : ℕ) : ℤ) + (((c * v) % q : ℕ) : ℝ) / q := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hdiv : ((c * v : ℕ) : ℝ) = (((c * v) % q : ℕ) : ℝ) + q * (((c * v) / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div (c * v) q).symm
  have e : ∀ r k : ℝ, ((c * v : ℕ) : ℝ) = r + q * k → ((c * v : ℕ) : ℝ) / q = k + r / q := by
    intro r k h; rw [h, add_div, mul_div_cancel_left₀ k (ne_of_gt hqr)]; ring
  have h2 : ((c : ℝ) / q) * v = ((c * v : ℕ) : ℝ) / q := by push_cast; ring
  rw [h2, e _ _ hdiv]
  first | norm_cast | simp | (push_cast; ring)

/-- Grid witness: if every residue `c v mod q` lies in `[b, q - b]` then `V` is `b/q`-lonely
(at the time `c/q`). -/
theorem lonely_of_grid (V : Finset ℕ) (q c b : ℕ) (hq : 0 < q)
    (h : ∀ v ∈ V, b ≤ (c * v) % q ∧ (c * v) % q + b ≤ q) :
    Lonely V ((b : ℝ) / q) := by
  refine ⟨(c : ℝ) / q, fun v hv => ?_⟩
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨h1, h2⟩ := h v hv
  refine le_dist1_of_decomp (((c * v) / q : ℕ) : ℤ) hqr (grid_decomp q c v hq) ?_ ?_
    (Nat.cast_nonneg b)
  · exact_mod_cast h1
  · exact_mod_cast h2

/-- Version with threshold `1/q`: no runner is divisible by `q` at the time `c/q`. -/
theorem lonely_of_grid_one (V : Finset ℕ) (q c : ℕ) (hq : 0 < q)
    (h : ∀ v ∈ V, (c * v) % q ≠ 0) : Lonely V (1 / (q : ℝ)) := by
  have := lonely_of_grid V q c 1 hq (fun v hv => by
    have h0 := h v hv
    have hlt := Nat.mod_lt (c * v) hq
    constructor <;> omega)
  simpa using this

lemma dist1_intCast (m : ℤ) : dist1 (m : ℝ) = 0 := by
  simp [dist1]

lemma dist1_eq_fract (y : ℝ) : dist1 y = dist1 (Int.fract y) := by
  conv_lhs => rw [← Int.fract_add_floor y]
  rw [dist1_add_int]

/-- Integer-time grid witness: `t = C/h` with `h ∤ C v` for all `v` is `1/h`-good. -/
theorem lonely_of_int_grid (V : Finset ℕ) (h : ℕ) (hh : 0 < h) (C : ℤ)
    (hC : ∀ v ∈ V, ¬ (h : ℤ) ∣ C * v) : Lonely V (1 / (h : ℝ)) := by
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hhz : (0 : ℤ) < h := by exact_mod_cast hh
  refine ⟨(C : ℝ) / h, fun v hv => ?_⟩
  have hr0 := Int.emod_nonneg (C * v) (ne_of_gt hhz)
  have hr1 := Int.emod_lt_of_pos (C * v) hhz
  have hr2 : (C * v) % (h : ℤ) ≠ 0 := fun h0 => hC v hv (Int.dvd_of_emod_eq_zero h0)
  have hdec := Int.emod_add_ediv (C * v) h
  refine le_dist1_of_decomp (R := (((C * v) % (h : ℤ) : ℤ) : ℝ)) ((C * v) / (h : ℤ)) hhr ?_
    ?_ ?_ (by norm_num)
  · have e : (C : ℝ) * v = (((C * v) % (h : ℤ) : ℤ) : ℝ) + h * (((C * v) / (h : ℤ) : ℤ) : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hdec
      push_cast at this ⊢
      linarith
    rw [div_mul_eq_mul_div, e, add_div, mul_div_cancel_left₀ _ (ne_of_gt hhr)]
    ring
  · have : (1 : ℤ) ≤ (C * v) % (h : ℤ) := by omega
    exact_mod_cast this
  · have : (C * v) % (h : ℤ) + 1 ≤ h := by omega
    exact_mod_cast this

/-- A good time `t` with `h t ∈ ℤ` gives a runner-wise non-divisibility certificate. -/
theorem not_dvd_of_good (t δ : ℝ) (h : ℕ) (hh : 0 < h) (C : ℤ) (hC : (h : ℝ) * t = C) (v : ℕ)
    (hδ : 0 < δ) (hv : δ ≤ dist1 (t * v)) : ¬ (h : ℤ) ∣ C * v := by
  rintro ⟨e, he⟩
  have hhr : (h : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hh)
  have ht : t * v = e := by
    have h1 : (h : ℝ) * (t * v) = h * e := by
      rw [← mul_assoc, hC]; exact_mod_cast he
    exact mul_left_cancel₀ hhr h1
  rw [ht, dist1_intCast] at hv
  linarith

lemma lonely_mono {V W : Finset ℕ} (hVW : V ⊆ W) {δ : ℝ} (h : Lonely W δ) : Lonely V δ := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun v hv => ht v (hVW hv)⟩

lemma lonely_anti {V : Finset ℕ} {δ δ' : ℝ} (h : Lonely V δ) (hle : δ' ≤ δ) : Lonely V δ' := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t, fun v hv => le_trans hle (ht v hv)⟩

lemma lonely_trivial (V : Finset ℕ) {δ : ℝ} (hδ : δ ≤ 0) : Lonely V δ :=
  ⟨0, fun v _ => le_trans hδ (dist1_nonneg _)⟩

/-- Adding a runner cannot raise the loneliness above `ML(V)`. -/
lemma not_lonely_insert_of_isML {V : Finset ℕ} {M : ℝ} (hM : IsML V M) (x : ℕ) {δ : ℝ}
    (hδ : M < δ) : ¬ Lonely (insert x V) δ :=
  fun h => hM.2 δ hδ (lonely_mono (Finset.subset_insert x V) h)

lemma isML_insert_le {V : Finset ℕ} {M M' : ℝ} (hM : IsML V M) (x : ℕ)
    (hM' : IsML (insert x V) M') : M' ≤ M := by
  by_contra h
  exact not_lonely_insert_of_isML hM x (not_le.1 h) hM'.1

/-- Deficiency criterion: `ML(V ∪ {x}) < ML(V)` iff `V ∪ {x}` is not `ML(V)`-lonely. -/
theorem deficient_iff {V : Finset ℕ} {M M' : ℝ} (hM : IsML V M) (x : ℕ)
    (hM' : IsML (insert x V) M') : M' < M ↔ ¬ Lonely (insert x V) M := by
  constructor
  · intro h hL; exact hM'.2 M h hL
  · intro hn
    rcases lt_or_eq_of_le (isML_insert_le hM x hM') with h | h
    · exact h
    · exact absurd (h ▸ hM'.1) hn

/-- Inert criterion (P5 `inertcrit`, trivial direction made explicit). -/
theorem lonely_insert_iff (V : Finset ℕ) (x : ℕ) (δ : ℝ) :
    Lonely (insert x V) δ ↔ ∃ t : ℝ, (∀ v ∈ V, δ ≤ dist1 (t * v)) ∧ δ ≤ dist1 (t * x) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t, fun v hv => ht v (Finset.mem_insert_of_mem hv), ht x (Finset.mem_insert_self x V)⟩
  · rintro ⟨t, hV, hx⟩
    refine ⟨t, fun v hv => ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hv'
    · exact hx
    · exact hV v hv'

end LRSpectrumFull.NewLaws
