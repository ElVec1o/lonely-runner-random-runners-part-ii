import Mathlib.Tactic.NormNum

/-!
# NewLaws.RootToriCounts: residue counts behind the deficiency proportions of Theorem RT(b)

**status: statement from an AI theory report (theory report 1), referee-checked by an AI referee (internal referee report T1: CORRECT), NOT human-reviewed; a successful compile settles correctness of THIS formal statement only.**  Source: internal theory report 1 Section 2.6, Theorem RT(b):
`θ_Φ = 1 - |M_Φ|/J_2(h) = 3/4, 2/3, 1/2` for A2, B2, G2.

By `RootTori.b2_lonely_iff` / `g2_lonely_iff` (and `RandomRunners.schur_lt_third_iff` for A2) a
primitive pair `(a,b)` is NON-deficient (`ML(Φ⁺(a,b)) = 1/h`) iff some `c ∈ [0,h)` has
`h ∤ c·φ(a,b)` for every positive root `φ`; this depends only on `(a mod h, b mod h)`.  Here
the finite counts over residue pairs are checked by `decide` (core Lean only, tiny):
* `primCount h` = number of `(i,j) ∈ [0,h)²` with `gcd(i,j,h) = 1` = Jordan `J_2(h)`: 8, 12, 24;
* `goodCount` = number of those with a good grid multiplier: 2 (A2), 4 (B2), 12 (G2) = `|M_Φ|`;
* hence the deficient proportions `(J_2 - |M|)/J_2` = 6/8, 8/12, 12/24.
Bridge NOT formalised: the passage from residue-class counts to the density of primitive pairs in
dilated regions (Möbius equidistribution, paper Lemma 18); only the class counts are proved.

Expected axioms: subsets of `propext`, `Classical.choice`, `Quot.sound` (`decide +kernel`, `norm_num`).
-/

namespace LRSpectrumFull.NewLaws.RootCounts

/-- Positive roots as coefficient pairs `(p,q)` (form `p a + q b`). -/
def rootsA2 : List (Nat × Nat) := [(1,0), (0,1), (1,1)]
def rootsB2 : List (Nat × Nat) := [(1,0), (0,1), (1,1), (2,1)]
def rootsG2 : List (Nat × Nat) := [(1,0), (0,1), (1,1), (2,1), (3,1), (3,2)]

/-- `c` is a good grid multiplier for the class `(i,j)` mod `h`. -/
def goodMult (h : Nat) (R : List (Nat × Nat)) (i j c : Nat) : Bool :=
  R.all (fun pq => (c * (pq.1 * i + pq.2 * j)) % h != 0)

def goodClass (h : Nat) (R : List (Nat × Nat)) (i j : Nat) : Bool :=
  (List.range h).any (fun c => goodMult h R i j c)

def primClass (h i j : Nat) : Bool := Nat.gcd (Nat.gcd i j) h == 1

def pairs (h : Nat) : List (Nat × Nat) :=
  (List.range h).flatMap (fun i => (List.range h).map (fun j => (i, j)))

def primCount (h : Nat) : Nat := ((pairs h).filter (fun p => primClass h p.1 p.2)).length

def goodCount (h : Nat) (R : List (Nat × Nat)) : Nat :=
  ((pairs h).filter (fun p => primClass h p.1 p.2 && goodClass h R p.1 p.2)).length

theorem J2_values : primCount 3 = 8 ∧ primCount 4 = 12 ∧ primCount 6 = 24 := by decide +kernel

theorem good_A2 : goodCount 3 rootsA2 = 2 := by decide +kernel
theorem good_B2 : goodCount 4 rootsB2 = 4 := by decide +kernel
theorem good_G2 : goodCount 6 rootsG2 = 12 := by decide +kernel

/-- Deficient classes: `6/8 = 3/4` (A2), `8/12 = 2/3` (B2), `12/24 = 1/2` (G2). -/
theorem deficient_counts :
    primCount 3 - goodCount 3 rootsA2 = 6 ∧ primCount 4 - goodCount 4 rootsB2 = 8 ∧
      primCount 6 - goodCount 6 rootsG2 = 12 := by decide +kernel

/-- `|M_Φ| = 2h/f` with `f = 3, 2, 1`: `2 = 6/3`, `4 = 8/2`, `12 = 12/1`. -/
theorem M_sizes : goodCount 3 rootsA2 * 3 = 2 * 3 ∧ goodCount 4 rootsB2 * 2 = 2 * 4 ∧
    goodCount 6 rootsG2 * 1 = 2 * 6 := by decide +kernel

/-- The corner constants `K_Φ = (h!/|Out Φ|) θ_Φ / (2 c₁ c₂)` = 9/8, 4, 30 as rationals
(arithmetic only; the probabilistic statement is not formalised, and per internal referee report T1 only
`liminf ≥ K_Φ` is unconditional; equality for B2, G2 rests on the YGKB/Cordella classifications). -/
theorem K_constants :
    (6 : Rat) / 2 * (3 / 4) / (2 * 1 * 1) = 9 / 8 ∧ (24 : Rat) / 1 * (2 / 3) / (2 * 2 * 1) = 4 ∧
      (720 : Rat) / 1 * (1 / 2) / (2 * 3 * 2) = 30 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end LRSpectrumFull.NewLaws.RootCounts
