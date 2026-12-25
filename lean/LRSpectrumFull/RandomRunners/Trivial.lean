import LRSpectrumFull.LonelyNPSearch2

/-!
# RandomRunners.Trivial: the strict trivial bound `ML(V) > 1/(2s)` for `s ≥ 2` speeds

**What is proved (statement in the repo's `LonelyNP` notation: `Lonely`, `IsML`, `dist1`).**

* `lonely_of_trimmed_bound`: the trimmed-arc union bound of `LonelyNP.exists_dyadic_good_le`, with the
  measure slack `∑_{v ≠ vmin} 2δ/v` kept explicit: if `|V| · 2δ - ∑_{v ∈ V, v ≠ vmin} 2δ/v < 1`
  (and `0 < δ ≤ 1/2`) then `V` is `δ`-lonely.
* `lonely_above_inv_two_card`: for a finite set `V` of `s ≥ 2` positive integers there is `δ > 1/(2s)`
  with `Lonely V δ`.
* `ML_gt_inv_two_card`: if `IsML V M` (`M` is the maximal loneliness of `V`) and `|V| ≥ 2` then
  `1/(2|V|) < M`.  This is the bound `κ(s) > 1/(2s)` of the internal report I report (Theorem B, step (i)), in
  the per-set form "every `s`-set has `ML > 1/(2s)`".
* `exists_ML_gt`: existence form.
* `card_one_sharp`: `IsML {1} (1/2)`, so the hypothesis `|V| ≥ 2` cannot be dropped
  (`1/(2·1) = 1/2` is attained).

The non-strict bound `ML ≥ 1/(2s)` was already in the tree: `LonelyNP.lonely_of_union_bound_le`
(`LonelyNPSearch2.lean`, built) and `LRSpectrumFull.ML_ge_inv_two_mul` (`MLLowerBound.lean`, NOT built,
not imported here).  The cover argument below is a verbatim copy of the cover step of
`LonelyNP.exists_dyadic_good_le` (built 2026-12-23); only the final inequality is changed.

**Status.** UNCONDITIONAL.  Source of truth: internal report I, Theorem B proof step (i)
("the `s` open sets `{t : ‖tu‖ < 1/(2s)}` all contain a neighbourhood of `0`, so their union has
measure `< 1`"); here the overlap is quantified by trimming the end arcs of every speed except the
least one.  Not stated in the released paper (the paper uses LRC instead).

**Expected axioms.** `propext`, `Classical.choice`, `Quot.sound` (measure theory uses choice).
-/

open Finset MeasureTheory Set

namespace RandomRunners

open LonelyNP

/-- **Strict trimmed union bound.**  The cover of `LonelyNP.exists_dyadic_good_le` (the full arcs of
the least speed `vmin`, the interior arcs of every other speed), with the slack kept. -/
theorem lonely_of_trimmed_bound (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) (vmin : ℕ)
    (hmin_mem : vmin ∈ V) (hmin_le : ∀ v ∈ V, vmin ≤ v) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hn : (V.card : ℝ) * (2 * δ) - ∑ v ∈ V.erase vmin, 2 * δ / (v : ℝ) < 1) : Lonely V δ := by
  have hvminpos := hpos vmin hmin_mem
  have hvminr : (0 : ℝ) < vmin := by exact_mod_cast hvminpos
  have hc1 : 1 ≤ V.card := Finset.card_pos.2 ⟨vmin, hmin_mem⟩
  have hcover : ∀ t ∈ Ico (0 : ℝ) 1, (∃ v ∈ V, dist1 (t * v) < δ) → ∃ v ∈ V, t ∈ Ct vmin δ v := by
    intro t ht ⟨v, hv, hlt⟩
    obtain ⟨ht0, ht1⟩ := ht
    by_cases hvv : v = vmin
    · refine ⟨v, hv, ?_⟩
      simp only [Ct, if_pos hvv]; exact hlt
    · by_cases hin : t ∈ Icc (δ / v) (1 - δ / v)
      · refine ⟨v, hv, ?_⟩
        simp only [Ct, if_neg hvv]; exact ⟨hlt, hin⟩
      · refine ⟨vmin, hmin_mem, ?_⟩
        simp only [Ct, if_pos rfl]
        have hvr : (0 : ℝ) < v := by exact_mod_cast hpos v hv
        have hle : (vmin : ℝ) ≤ v := by exact_mod_cast hmin_le v hv
        have hdiv : δ / v ≤ δ / vmin := div_le_div_of_nonneg_left hδ.le hvminr hle
        show dist1 (t * vmin) < δ
        by_cases hlow : t < δ / v
        · have : t * vmin < δ := by
            have : t < δ / vmin := lt_of_lt_of_le hlow hdiv
            rwa [lt_div_iff₀ hvminr] at this
          calc dist1 (t * vmin) ≤ |t * vmin - ((0 : ℤ) : ℝ)| := dist1_le_abs_sub _ 0
            _ = t * vmin := by
                rw [Int.cast_zero, sub_zero]; exact abs_of_nonneg (mul_nonneg ht0 hvminr.le)
            _ < δ := this
        · have hhigh : 1 - δ / v < t := by
            by_contra hh
            exact hin ⟨not_lt.1 hlow, not_lt.1 hh⟩
          have : (1 - t) * vmin < δ := by
            have : 1 - t < δ / vmin := by linarith
            rwa [lt_div_iff₀ hvminr] at this
          calc dist1 (t * vmin) ≤ |t * vmin - ((vmin : ℤ) : ℝ)| := dist1_le_abs_sub _ vmin
            _ = (1 - t) * vmin := by
                rw [show t * (vmin : ℝ) - ((vmin : ℤ) : ℝ) = -((1 - t) * vmin) by push_cast; ring,
                  abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hvminr.le)]
            _ < δ := this
  have hsum : ∑ v ∈ V, (volume (Ct vmin δ v ∩ Ico 0 1)).toReal < 1 := by
    have hsplit := Finset.add_sum_erase V (fun v => (volume (Ct vmin δ v ∩ Ico 0 1)).toReal) hmin_mem
    rw [← hsplit]
    have hb1 := vol_Ct_eq vmin hvminpos δ hδ hδ2
    have hb2 : ∑ v ∈ V.erase vmin, (volume (Ct vmin δ v ∩ Ico 0 1)).toReal
        ≤ ∑ v ∈ V.erase vmin, (2 * δ - 2 * δ / v) := by
      apply Finset.sum_le_sum
      intro v hv
      exact vol_Ct_ne vmin v (hpos v (Finset.mem_of_mem_erase hv)) (Finset.ne_of_mem_erase hv) δ hδ hδ2
    have hcardE : ((V.erase vmin).card : ℝ) = V.card - 1 := by
      rw [Finset.card_erase_of_mem hmin_mem, Nat.cast_sub (by omega)]; simp
    have hsumE : ∑ v ∈ V.erase vmin, (2 * δ - 2 * δ / (v : ℝ))
        = ((V.card : ℝ) - 1) * (2 * δ) - ∑ v ∈ V.erase vmin, 2 * δ / (v : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcardE]
    linarith
  obtain ⟨a, _, t, _, ht⟩ :=
    exists_dyadic_good_of_cover V (Ct vmin δ) (Ct_meas vmin δ) hcover hsum 0
  exact ⟨t, ht⟩

/-- **The strict trivial bound, existence form.**  A set of `s ≥ 2` positive integers is `δ`-lonely
for some `δ > 1/(2s)`; explicitly `δ = 1/(2s - S)` with `S = ∑_{v ≠ min V} 1/v ∈ (0, s-1]`. -/
theorem lonely_above_inv_two_card (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) (hcard : 2 ≤ V.card) :
    ∃ δ : ℝ, 1 / (2 * (V.card : ℝ)) < δ ∧ Lonely V δ := by
  have hne : V.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨vmin, hvmin⟩ : ∃ m, m = V.min' hne := ⟨_, rfl⟩
  have hmin_mem : vmin ∈ V := by rw [hvmin]; exact Finset.min'_mem V hne
  have hmin_le : ∀ v ∈ V, vmin ≤ v := fun v hv => by rw [hvmin]; exact Finset.min'_le V v hv
  have hn2 : (2 : ℝ) ≤ V.card := by exact_mod_cast hcard
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ v ∈ V.erase vmin, (1 : ℝ) / v := ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rw [hS]
    apply Finset.sum_pos
    · intro v hv
      have : (0 : ℝ) < v := by exact_mod_cast hpos v (Finset.mem_of_mem_erase hv)
      positivity
    · apply Finset.card_pos.1
      rw [Finset.card_erase_of_mem hmin_mem]; omega
  have hcardE : ((V.erase vmin).card : ℝ) = V.card - 1 := by
    rw [Finset.card_erase_of_mem hmin_mem, Nat.cast_sub (by omega)]; simp
  have hS1 : S ≤ V.card - 1 := by
    rw [hS]
    calc ∑ v ∈ V.erase vmin, (1 : ℝ) / v ≤ ∑ v ∈ V.erase vmin, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro v hv
          have h1 : (1 : ℝ) ≤ v := by exact_mod_cast hpos v (Finset.mem_of_mem_erase hv)
          rw [div_le_one (by linarith)]; exact h1
      _ = V.card - 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcardE]
  have hD : 0 < 2 * (V.card : ℝ) - S := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (2 * (V.card : ℝ) - S) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact one_div_pos.mpr hD
  have hδ2 : δ ≤ 1 / 2 := by
    rw [hδdef]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hmul : δ * (2 * (V.card : ℝ) - S) = 1 := by rw [hδdef]; exact one_div_mul_cancel hD.ne'
  have hlt : 1 / (2 * (V.card : ℝ)) < δ := by
    rw [hδdef]; exact one_div_lt_one_div_of_lt hD (by linarith)
  have hsumS : ∑ v ∈ V.erase vmin, 2 * δ / (v : ℝ) = 2 * δ * S := by
    rw [hS, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hδS : 0 < δ * S := mul_pos hδ hS0
  refine ⟨δ, hlt, lonely_of_trimmed_bound V hpos vmin hmin_mem hmin_le hδ hδ2 ?_⟩
  rw [hsumS]
  linarith

/-- **`κ(s) > 1/(2s)`, per set.**  If `M` is the maximal loneliness of a set `V` of `s ≥ 2` positive
integers then `M > 1/(2s)`. -/
theorem ML_gt_inv_two_card (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) (hcard : 2 ≤ V.card) {M : ℝ}
    (hM : IsML V M) : 1 / (2 * (V.card : ℝ)) < M := by
  obtain ⟨δ, hlt, hL⟩ := lonely_above_inv_two_card V hpos hcard
  have hle : δ ≤ M := by
    by_contra h
    exact hM.2 δ (not_le.1 h) hL
  linarith

/-- Existence form: the maximal loneliness exists and exceeds `1/(2s)`. -/
theorem exists_ML_gt (V : Finset ℕ) (hpos : ∀ v ∈ V, 0 < v) (hcard : 2 ≤ V.card) :
    ∃ M : ℝ, IsML V M ∧ 1 / (2 * (V.card : ℝ)) < M := by
  obtain ⟨M, hM⟩ := exists_isML V (Finset.card_pos.1 (by omega))
  exact ⟨M, hM, ML_gt_inv_two_card V hpos hcard hM⟩

/-- Sharpness of the hypothesis `|V| ≥ 2`: one speed has maximal loneliness exactly `1/2 = 1/(2·1)`. -/
theorem card_one_sharp : IsML ({1} : Finset ℕ) (1 / 2) := by
  have := isML_of_check {1} (by decide) (by decide) 1 2 (by norm_num) (by norm_num)
    ⟨1, by decide, 0, by decide, by decide⟩ 2 (by decide) (by
      intro c hc b hb h1 h2 v hv s hs
      simp at hv; subst hv
      refine ⟨1, by simp, ?_⟩
      simp only [verify]; omega)
  simpa using this

end RandomRunners
