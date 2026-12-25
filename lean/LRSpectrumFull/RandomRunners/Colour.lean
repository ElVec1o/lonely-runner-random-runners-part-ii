import LRSpectrumFull.RandomRunners.Schur
import Mathlib.Combinatorics.SimpleGraph.Coloring.VertexColoring

/-!
# RandomRunners.Colour: integer distance graphs, the 3-colouring argument and `χ = 4`

`distGraph D` is the graph `G(ℤ, D)` on `ℤ` with `a ~ b` iff `b - a ∈ D` or `a - b ∈ D` (and `a ≠ b`),
built with Mathlib's `SimpleGraph.fromRel`; colourability is Mathlib's `SimpleGraph.Colorable`.

* `no_three_colouring` (combinatorial core of the paper's Corollary 16, lower bound at `k = 3`):
  if `x, y ∈ ℤ` are coprime and `3 ∤ y - x`, no map `c : ℤ → Fin 3` is proper for the distances
  `x, y, x + y`.  (The two triangles `{m, m+x, m+x+y}`, `{m, m+y, m+x+y}` force `c(m+x) = c(m+y)`,
  hence periods `y - x`, `3x`, `3y`, whose gcd is `1`.)
* `schur_not_colorable_three`: the graph version, `¬ Colorable 3` for `D = {x, y, x+y}`.
* `colorable_of_good_time` (the paper's colouring `m ↦ ⌊k {mt}⌋`, after Czerwiński): a time `t`
  with `‖t d‖ ≥ 1/k` for all `d ∈ D` gives a proper `k`-colouring; `colorable_of_lonely` is the
  `Lonely` form, i.e. `ML(D) ≥ 1/k ⟹ χ(G(ℤ, D)) ≤ k`.
* `schur_colorable_four`, `schur_colorable_three`, `schur_not_colorable_two`, and
  `schur_chromatic`: for coprime positive `x, y`, `G(ℤ, {x, y, x+y})` is 4-colourable, not
  2-colourable, and 3-colourable iff `x ≡ y (mod 3)` (via Theorem D, `RandomRunners.Schur`).
  `schur_chromaticNumber` restates the non-congruent case as `chromaticNumber = 3 + 1`.

**Status.** UNCONDITIONAL.  Source of truth: released paper, proof of Corollary 16 (`cor:graph`):
the colouring `⌊k' {mt}⌋` and the 3-colouring argument for `D' = {x, y, x+y}`.

**Expected axioms.** `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace RandomRunners

open LonelyNP

/-- The integer distance graph `G(ℤ, D)`. -/
def distGraph (D : Set ℤ) : SimpleGraph ℤ := SimpleGraph.fromRel (fun a b => b - a ∈ D)

lemma distGraph_adj (D : Set ℤ) (m d : ℤ) (hd : d ∈ D) (hd0 : d ≠ 0) :
    (distGraph D).Adj m (m + d) := by
  rw [distGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => hd0 (by omega), Or.inl ?_⟩
  simpa using hd

/-! ### Three colours: the core argument -/

lemma fin3_third : ∀ p q a b : Fin 3, p ≠ q → a ≠ p → a ≠ q → b ≠ p → b ≠ q → a = b := by
  decide

lemma fin2_triangle : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a ≠ c → False := by
  decide

/-- The two triangles through `m` and `m + a + b` force `c (m + a) = c (m + b)`. -/
lemma swap_eq (c : ℤ → Fin 3) (a b : ℤ) (ha : ∀ m, c m ≠ c (m + a)) (hb : ∀ m, c m ≠ c (m + b))
    (hab : ∀ m, c m ≠ c (m + (a + b))) (m : ℤ) : c (m + a) = c (m + b) := by
  apply fin3_third (c m) (c (m + (a + b)))
  · exact hab m
  · exact (ha m).symm
  · have h := hb (m + a)
    rwa [add_assoc] at h
  · exact (hb m).symm
  · have h := ha (m + b)
    rwa [add_assoc, add_comm b a] at h

lemma tri_two (c : ℤ → Fin 3) (a b : ℤ) (ha : ∀ m, c m ≠ c (m + a)) (hb : ∀ m, c m ≠ c (m + b))
    (hab : ∀ m, c m ≠ c (m + (a + b))) (m : ℤ) : c m ≠ c (m + a + a) := by
  rw [swap_eq c a b ha hb hab (m + a)]
  have h := hab m
  rwa [← add_assoc] at h

/-- `3a` is a period. -/
lemma period_three (c : ℤ → Fin 3) (a b : ℤ) (ha : ∀ m, c m ≠ c (m + a))
    (hb : ∀ m, c m ≠ c (m + b)) (hab : ∀ m, c m ≠ c (m + (a + b))) (m : ℤ) :
    c (m + 3 * a) = c m := by
  have e : m + 3 * a = m + a + a + a := by ring
  rw [e]
  apply fin3_third (c (m + a)) (c (m + a + a))
  · exact ha (m + a)
  · exact (tri_two c a b ha hb hab (m + a)).symm
  · exact (ha (m + a + a)).symm
  · exact ha m
  · exact tri_two c a b ha hb hab m

lemma period_nat {α : Type*} (c : ℤ → α) (p : ℤ) (hp : ∀ m, c (m + p) = c m) :
    ∀ k : ℕ, ∀ m, c (m + (k : ℤ) * p) = c m := by
  intro k
  induction k with
  | zero => intro m; simp
  | succ k ih =>
    intro m
    rw [show m + ((k + 1 : ℕ) : ℤ) * p = (m + (k : ℤ) * p) + p by push_cast; ring, hp, ih]

lemma period_int {α : Type*} (c : ℤ → α) (p : ℤ) (hp : ∀ m, c (m + p) = c m) (k m : ℤ) :
    c (m + k * p) = c m := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact period_nat c p hp n m
  · have h := period_nat c p hp n (m + -(n : ℤ) * p)
    rw [show m + -(n : ℤ) * p + (n : ℤ) * p = m by ring] at h
    exact h.symm

/-- **The 3-colouring argument.**  For coprime `x, y` with `3 ∤ y - x` there is no proper
3-colouring of `ℤ` for the distances `x, y, x+y`. -/
theorem no_three_colouring (x y : ℤ) (hcop : IsCoprime x y) (h3 : ¬ (3 : ℤ) ∣ (y - x))
    (c : ℤ → Fin 3) (hx : ∀ m, c m ≠ c (m + x)) (hy : ∀ m, c m ≠ c (m + y))
    (hxy : ∀ m, c m ≠ c (m + (x + y))) : False := by
  have hyx : ∀ m, c m ≠ c (m + (y + x)) := fun m => by rw [add_comm y x]; exact hxy m
  have p1 : ∀ m, c (m + (y - x)) = c m := fun m => by
    have h := swap_eq c x y hx hy hxy (m - x)
    rw [show m - x + x = m by ring, show m - x + y = m + (y - x) by ring] at h
    exact h.symm
  have p2 : ∀ m, c (m + 3 * x) = c m := period_three c x y hx hy hxy
  have p3 : ∀ m, c (m + 3 * y) = c m := period_three c y x hy hx hyx
  obtain ⟨u, v, huv⟩ := hcop
  obtain ⟨e, f, hef⟩ : ∃ e f : ℤ, e * 3 + f * (y - x) = 1 := by
    rcases (show (y - x) % 3 = 1 ∨ (y - x) % 3 = 2 by omega) with h | h
    · exact ⟨-((y - x) / 3), 1, by omega⟩
    · exact ⟨(y - x) / 3 + 1, -1, by omega⟩
  have hone : ∀ m, c (m + 1) = c m := by
    intro m
    have hcomb : (1 : ℤ) = e * u * (3 * x) + e * v * (3 * y) + f * (y - x) := by
      linear_combination (-3 * e) * huv - hef
    rw [hcomb, ← add_assoc, ← add_assoc, period_int c _ p1 f, period_int c _ p3 (e * v),
      period_int c _ p2 (e * u)]
  have h0 := period_int c 1 hone x 0
  rw [zero_add, mul_one] at h0
  exact hx 0 (by rw [zero_add]; exact h0.symm)

/-- **Graph form.**  For coprime positive `x, y` with `x ≢ y (mod 3)`,
`χ(G(ℤ, {x, y, x+y})) ≥ 4`. -/
theorem schur_not_colorable_three (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hcop : Nat.Coprime x y)
    (h3 : x % 3 ≠ y % 3) :
    ¬ (distGraph {(x : ℤ), (y : ℤ), (x : ℤ) + y}).Colorable 3 := by
  rintro ⟨C⟩
  have hxD : (x : ℤ) ∈ ({(x : ℤ), (y : ℤ), (x : ℤ) + y} : Set ℤ) := Set.mem_insert _ _
  have hyD : (y : ℤ) ∈ ({(x : ℤ), (y : ℤ), (x : ℤ) + y} : Set ℤ) :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hxyD : (x : ℤ) + y ∈ ({(x : ℤ), (y : ℤ), (x : ℤ) + y} : Set ℤ) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hx0 : (x : ℤ) ≠ 0 := by omega
  have hy0 : (y : ℤ) ≠ 0 := by omega
  have hxy0 : (x : ℤ) + y ≠ 0 := by omega
  have hd3 : ¬ (3 : ℤ) ∣ ((y : ℤ) - x) := by omega
  exact no_three_colouring (x : ℤ) (y : ℤ) (Nat.isCoprime_iff_coprime.mpr hcop) hd3 (fun m => C m)
    (fun m => C.valid (distGraph_adj _ m _ hxD hx0))
    (fun m => C.valid (distGraph_adj _ m _ hyD hy0))
    (fun m => C.valid (distGraph_adj _ m _ hxyD hxy0))

/-- The triangle `0, x, x+y` rules out two colours. -/
theorem schur_not_colorable_two (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    ¬ (distGraph {(x : ℤ), (y : ℤ), (x : ℤ) + y}).Colorable 2 := by
  rintro ⟨C⟩
  have hxD : (x : ℤ) ∈ ({(x : ℤ), (y : ℤ), (x : ℤ) + y} : Set ℤ) := Set.mem_insert _ _
  have hyD : (y : ℤ) ∈ ({(x : ℤ), (y : ℤ), (x : ℤ) + y} : Set ℤ) :=
    Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hxyD : (x : ℤ) + y ∈ ({(x : ℤ), (y : ℤ), (x : ℤ) + y} : Set ℤ) :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h1 := C.valid (distGraph_adj _ 0 _ hxD (by omega))
  have h2 := C.valid (distGraph_adj _ (0 + (x : ℤ)) _ hyD (by omega))
  have h3 := C.valid (distGraph_adj _ 0 _ hxyD (by omega))
  rw [add_assoc] at h2
  exact fin2_triangle _ _ _ h1 h2 h3

/-! ### From a good time to a colouring -/

lemma dist1_le_abs (z : ℝ) : dist1 z ≤ |z| := by
  have h : dist1 z ≤ |z - ((0 : ℤ) : ℝ)| := round_le z 0
  rwa [Int.cast_zero, sub_zero] at h

lemma floorColour_lt (k : ℕ) (hk : 0 < k) (t : ℝ) (m : ℤ) :
    (⌊(k : ℝ) * Int.fract (t * m)⌋).toNat < k := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have h0 : 0 ≤ ⌊(k : ℝ) * Int.fract (t * m)⌋ :=
    Int.floor_nonneg.2 (mul_nonneg hkr.le (Int.fract_nonneg _))
  have h1 : ⌊(k : ℝ) * Int.fract (t * m)⌋ < (k : ℤ) := by
    rw [Int.floor_lt]
    have h := mul_lt_mul_of_pos_left (Int.fract_lt_one (t * m)) hkr
    push_cast
    linarith
  omega

/-- The colouring `m ↦ ⌊k {t m}⌋ ∈ Fin k`. -/
noncomputable def floorColour (k : ℕ) (hk : 0 < k) (t : ℝ) (m : ℤ) : Fin k :=
  ⟨(⌊(k : ℝ) * Int.fract (t * m)⌋).toNat, floorColour_lt k hk t m⟩

/-- **`ML(D) ≥ 1/k ⟹ χ(G(ℤ, D)) ≤ k`** (time form). -/
theorem colorable_of_good_time (S : Set ℤ) (k : ℕ) (hk : 0 < k) (t : ℝ)
    (ht : ∀ d ∈ S, 1 / (k : ℝ) ≤ dist1 (t * d)) : (distGraph S).Colorable k := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨SimpleGraph.Coloring.mk (floorColour k hk t) ?_⟩
  intro a b hab hcol
  rw [distGraph, SimpleGraph.fromRel_adj] at hab
  obtain ⟨-, hrel⟩ := hab
  have hval : (⌊(k : ℝ) * Int.fract (t * a)⌋).toNat = (⌊(k : ℝ) * Int.fract (t * b)⌋).toNat :=
    congrArg Fin.val hcol
  have h0a : 0 ≤ ⌊(k : ℝ) * Int.fract (t * a)⌋ :=
    Int.floor_nonneg.2 (mul_nonneg hkr.le (Int.fract_nonneg _))
  have h0b : 0 ≤ ⌊(k : ℝ) * Int.fract (t * b)⌋ :=
    Int.floor_nonneg.2 (mul_nonneg hkr.le (Int.fract_nonneg _))
  have hfl : ⌊(k : ℝ) * Int.fract (t * a)⌋ = ⌊(k : ℝ) * Int.fract (t * b)⌋ := by omega
  have hlt := Int.abs_sub_lt_one_of_floor_eq_floor hfl
  have hdiff : |Int.fract (t * a) - Int.fract (t * b)| < 1 / k := by
    rw [lt_div_iff₀ hkr]
    have e : (k : ℝ) * Int.fract (t * a) - k * Int.fract (t * b)
        = (Int.fract (t * a) - Int.fract (t * b)) * k := by ring
    rw [e, abs_mul, abs_of_nonneg hkr.le] at hlt
    exact hlt
  rcases hrel with h | h
  · have hd := ht (b - a) h
    have e : t * ((b - a : ℤ) : ℝ)
        = (Int.fract (t * b) - Int.fract (t * a)) + ((⌊t * b⌋ - ⌊t * a⌋ : ℤ) : ℝ) := by
      push_cast
      linarith [Int.floor_add_fract (t * (b : ℝ)), Int.floor_add_fract (t * (a : ℝ))]
    rw [e, dist1_add_int] at hd
    have h2 := dist1_le_abs (Int.fract (t * b) - Int.fract (t * a))
    rw [abs_sub_comm] at h2
    linarith
  · have hd := ht (a - b) h
    have e : t * ((a - b : ℤ) : ℝ)
        = (Int.fract (t * a) - Int.fract (t * b)) + ((⌊t * a⌋ - ⌊t * b⌋ : ℤ) : ℝ) := by
      push_cast
      linarith [Int.floor_add_fract (t * (b : ℝ)), Int.floor_add_fract (t * (a : ℝ))]
    rw [e, dist1_add_int] at hd
    have h2 := dist1_le_abs (Int.fract (t * a) - Int.fract (t * b))
    linarith

/-- **`ML(D) ≥ 1/k ⟹ χ(G(ℤ, D)) ≤ k`** (`Lonely` form, `D` a finite set of positive integers). -/
theorem colorable_of_lonely (V : Finset ℕ) (k : ℕ) (hk : 0 < k) (hL : Lonely V (1 / (k : ℝ))) :
    (distGraph {z : ℤ | ∃ v ∈ V, z = v}).Colorable k := by
  obtain ⟨t, ht⟩ := hL
  apply colorable_of_good_time _ k hk t
  rintro d ⟨v, hv, rfl⟩
  have h := ht v hv
  exact_mod_cast h

/-! ### Schur triples: `χ ∈ {3, 4}` decided by the residues mod 3 -/

lemma schurVal_ge_quarter (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : 1 / 4 ≤ schurVal x y := by
  unfold schurVal
  split_ifs with h1 h2
  · norm_num
  · have h4 : (4 : ℝ) ≤ (x : ℝ) + 2 * y := by exact_mod_cast (show 4 ≤ x + 2 * y by omega)
    have : 1 / (3 * ((x : ℝ) + 2 * y)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  · have h4 : (4 : ℝ) ≤ 2 * (x : ℝ) + y := by exact_mod_cast (show 4 ≤ 2 * x + y by omega)
    have : 1 / (3 * (2 * (x : ℝ) + y)) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith

/-- A good time for `{x, y, x+y}` at level `1/k` is a good time for the integer set. -/
lemma schur_good_time (x y k : ℕ) (t : ℝ)
    (h1 : 1 / (k : ℝ) ≤ dist1 (t * x)) (h2 : 1 / (k : ℝ) ≤ dist1 (t * y))
    (h3 : 1 / (k : ℝ) ≤ dist1 (t * x + t * y)) :
    ∀ d ∈ ({(x : ℤ), (y : ℤ), (x : ℤ) + y} : Set ℤ), 1 / (k : ℝ) ≤ dist1 (t * d) := by
  rintro d (rfl | rfl | rfl)
  · exact_mod_cast h1
  · exact_mod_cast h2
  · push_cast
    rw [mul_add]
    exact h3

/-- `G(ℤ, {x, y, x+y})` is 4-colourable for coprime positive `x, y` (Theorem D gives `ML ≥ 1/4`). -/
theorem schur_colorable_four (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hcop : Nat.Coprime x y) :
    (distGraph {(x : ℤ), (y : ℤ), (x : ℤ) + y}).Colorable 4 := by
  obtain ⟨t, h1, h2, h3⟩ := (lonely_schur_iff x y _).1 (schur_value x y hx hy hcop).1
  have hq := schurVal_ge_quarter x y hx hy
  have e : (1 : ℝ) / ((4 : ℕ) : ℝ) = 1 / 4 := by norm_num
  apply colorable_of_good_time _ 4 (by norm_num) t
  apply schur_good_time x y 4 t
  · rw [e]; linarith
  · rw [e]; linarith
  · rw [e]; linarith

/-- `G(ℤ, {x, y, x+y})` is 3-colourable when `x ≡ y ≢ 0 (mod 3)` (Theorem D gives `ML = 1/3`). -/
theorem schur_colorable_three (x y : ℕ) (h3 : ¬ 3 ∣ x) (hxy : x % 3 = y % 3) :
    (distGraph {(x : ℤ), (y : ℤ), (x : ℤ) + y}).Colorable 3 := by
  obtain ⟨t, h1, h2, h3'⟩ := (lonely_schur_iff x y _).1 (schur_cong x y h3 hxy).1
  have e : (1 : ℝ) / ((3 : ℕ) : ℝ) = 1 / 3 := by norm_num
  apply colorable_of_good_time _ 3 (by norm_num) t
  apply schur_good_time x y 3 t
  · rw [e]; exact h1
  · rw [e]; exact h2
  · rw [e]; exact h3'

/-- **Chromatic number of a Schur triple.**  For coprime positive `x, y`:
`G(ℤ, {x, y, x+y})` is 4-colourable, not 2-colourable, and 3-colourable iff `x ≡ y (mod 3)`. -/
theorem schur_chromatic (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hcop : Nat.Coprime x y) :
    (distGraph {(x : ℤ), (y : ℤ), (x : ℤ) + y}).Colorable 4 ∧
      ¬ (distGraph {(x : ℤ), (y : ℤ), (x : ℤ) + y}).Colorable 2 ∧
      ((distGraph {(x : ℤ), (y : ℤ), (x : ℤ) + y}).Colorable 3 ↔ x % 3 = y % 3) := by
  refine ⟨schur_colorable_four x y hx hy hcop, schur_not_colorable_two x y hx hy, ?_, ?_⟩
  · intro hc
    by_contra hne
    exact schur_not_colorable_three x y hx hy hcop hne hc
  · intro hxy
    refine schur_colorable_three x y ?_ hxy
    intro h3x
    have h3y : 3 ∣ y := by omega
    have hg : Nat.gcd x y = 1 := hcop
    have h33 := Nat.dvd_gcd h3x h3y
    rw [hg] at h33
    omega

/-- Mathlib form: the chromatic number is `3 + 1` when `x ≢ y (mod 3)`. -/
theorem schur_chromaticNumber (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hcop : Nat.Coprime x y)
    (h3 : x % 3 ≠ y % 3) :
    (distGraph {(x : ℤ), (y : ℤ), (x : ℤ) + y}).chromaticNumber = ((3 : ℕ) : ℕ∞) + 1 :=
  SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.2
    ⟨schur_colorable_four x y hx hy hcop, schur_not_colorable_three x y hx hy hcop h3⟩

end RandomRunners
