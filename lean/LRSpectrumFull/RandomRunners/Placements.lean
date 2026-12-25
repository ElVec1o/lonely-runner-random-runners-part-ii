import Mathlib.Data.Real.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# RandomRunners.Placements: the 24 placements of `{a, b, a+b, 2a+b}` are distinct (paper Lemma 19)

Rows `r₀ = (1,0)`, `r₁ = (0,1)`, `r₂ = (1,1)`, `r₃ = (2,1)` (components `r1`, `r2` below).  For a map
`p : Fin 4 → Fin 4` ("coordinate `j` carries role `p j`") let
`W p = {X ∈ ℝ⁴ : ∃ (a, b), X_j = r_{p j} · (a, b) for all j}`.
The paper's `W_σ` (role `i` in coordinate `σ(i)`) is `W σ.symm`.

* `roles_core` (decidable, `decide +kernel`): if four distinct roles satisfy
  `r_c = r_a + r_b` and `r_d = 2 r_a + r_b`, then `(a, b, c, d) = (0, 1, 2, 3)`.
* `W_subset_eq`: `W p ⊆ W q → p = q` for permutations `p, q`.
* `placements_distinct`: `W σ.symm = W τ.symm → σ = τ`, i.e. the 24 subspaces are pairwise distinct;
  `placements_injective` is the same statement as injectivity.

**Status.** UNCONDITIONAL.  Source of truth: released paper, Lemma 19 (`lem:placements`).  The proof
here needs only one inclusion and two test vectors (`u = e₁`, `u = e₂`), not the linear map `g` of
the paper.

**Expected axioms.** `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel` adds none).
-/

namespace RandomRunners

/-- First components of the rows `(1,0), (0,1), (1,1), (2,1)`. -/
def r1 : Fin 4 → ℤ := ![1, 0, 1, 2]
/-- Second components of the rows `(1,0), (0,1), (1,1), (2,1)`. -/
def r2 : Fin 4 → ℤ := ![0, 1, 1, 1]

/-- The placement subspace: coordinate `j` carries role `p j`. -/
def Wpl (p : Fin 4 → Fin 4) : Set (Fin 4 → ℝ) :=
  {X | ∃ a b : ℝ, ∀ j, X j = (r1 (p j) : ℝ) * a + (r2 (p j) : ℝ) * b}

/-- The finite core: the only assignment of four distinct roles compatible with the two linear
relations `r₂ = r₀ + r₁`, `r₃ = 2r₀ + r₁` is the identity. -/
theorem roles_core : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
    r1 c = r1 a + r1 b → r2 c = r2 a + r2 b →
    r1 d = 2 * r1 a + r1 b → r2 d = 2 * r2 a + r2 b →
    a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3 := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [r1, r2]

/-- One inclusion between placement subspaces forces equality of the permutations. -/
theorem W_subset_eq (p q : Equiv.Perm (Fin 4)) (h : Wpl p ⊆ Wpl q) : p = q := by
  -- the two test vectors `u = e₁`, `u = e₂`
  have m1 : (fun j => ((r1 (p j) : ℤ) : ℝ)) ∈ Wpl p := ⟨1, 0, fun j => by simp⟩
  have m2 : (fun j => ((r2 (p j) : ℤ) : ℝ)) ∈ Wpl p := ⟨0, 1, fun j => by simp⟩
  obtain ⟨a1, b1, e1⟩ := h m1
  obtain ⟨a2, b2, e2⟩ := h m2
  have k1 : ∀ i, ((r1 (p (q.symm i)) : ℤ) : ℝ) = (r1 i : ℝ) * a1 + (r2 i : ℝ) * b1 := by
    intro i
    have h1 := e1 (q.symm i)
    simpa only [Equiv.apply_symm_apply] using h1
  have k2 : ∀ i, ((r2 (p (q.symm i)) : ℤ) : ℝ) = (r1 i : ℝ) * a2 + (r2 i : ℝ) * b2 := by
    intro i
    have h1 := e2 (q.symm i)
    simpa only [Equiv.apply_symm_apply] using h1
  have v0 : r1 0 = 1 ∧ r2 0 = 0 := ⟨rfl, rfl⟩
  have v1 : r1 1 = 0 ∧ r2 1 = 1 := ⟨rfl, rfl⟩
  have v2 : r1 2 = 1 ∧ r2 2 = 1 := ⟨rfl, rfl⟩
  have v3 : r1 3 = 2 ∧ r2 3 = 1 := ⟨rfl, rfl⟩
  have k10 := k1 0
  have k11 := k1 1
  have k12 := k1 2
  have k13 := k1 3
  have k20 := k2 0
  have k21 := k2 1
  have k22 := k2 2
  have k23 := k2 3
  rw [v0.1, v0.2] at k10 k20
  rw [v1.1, v1.2] at k11 k21
  rw [v2.1, v2.2] at k12 k22
  rw [v3.1, v3.2] at k13 k23
  push_cast at k10 k11 k12 k13 k20 k21 k22 k23
  -- the integer relations between the roles `π i = p (q.symm i)`
  have c1 : r1 (p (q.symm 2)) = r1 (p (q.symm 0)) + r1 (p (q.symm 1)) := by
    have : ((r1 (p (q.symm 2)) : ℤ) : ℝ) = (r1 (p (q.symm 0)) : ℝ) + (r1 (p (q.symm 1)) : ℝ) := by
      linarith
    exact_mod_cast this
  have c2 : r2 (p (q.symm 2)) = r2 (p (q.symm 0)) + r2 (p (q.symm 1)) := by
    have : ((r2 (p (q.symm 2)) : ℤ) : ℝ) = (r2 (p (q.symm 0)) : ℝ) + (r2 (p (q.symm 1)) : ℝ) := by
      linarith
    exact_mod_cast this
  have c3 : r1 (p (q.symm 3)) = 2 * r1 (p (q.symm 0)) + r1 (p (q.symm 1)) := by
    have : ((r1 (p (q.symm 3)) : ℤ) : ℝ) = 2 * (r1 (p (q.symm 0)) : ℝ) + (r1 (p (q.symm 1)) : ℝ) := by
      linarith
    exact_mod_cast this
  have c4 : r2 (p (q.symm 3)) = 2 * r2 (p (q.symm 0)) + r2 (p (q.symm 1)) := by
    have : ((r2 (p (q.symm 3)) : ℤ) : ℝ) = 2 * (r2 (p (q.symm 0)) : ℝ) + (r2 (p (q.symm 1)) : ℝ) := by
      linarith
    exact_mod_cast this
  have hinj : Function.Injective (fun i => p (q.symm i)) := p.injective.comp q.symm.injective
  obtain ⟨h0, h1, h2, h3⟩ := roles_core (p (q.symm 0)) (p (q.symm 1)) (p (q.symm 2)) (p (q.symm 3))
    (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide)) (hinj.ne (by decide)) c1 c2 c3 c4
  have hall : ∀ i, p (q.symm i) = i := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  refine Equiv.ext fun j => ?_
  have := hall (q j)
  rw [Equiv.symm_apply_apply] at this
  exact this

/-- **Paper Lemma 19.**  The 24 placement subspaces `W_σ` are pairwise distinct. -/
theorem placements_distinct (σ τ : Equiv.Perm (Fin 4)) (h : Wpl σ.symm = Wpl τ.symm) : σ = τ := by
  have hst : σ.symm = τ.symm := W_subset_eq σ.symm τ.symm (by intro X hX; rw [← h]; exact hX)
  have h2 := congrArg Equiv.symm hst
  simpa only [Equiv.symm_symm] using h2

theorem placements_injective : Function.Injective (fun σ : Equiv.Perm (Fin 4) => Wpl σ.symm) :=
  fun σ τ h => placements_distinct σ τ h

end RandomRunners
