module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Field.ZMod

public section

/-!
# Restricted sums in finite abelian groups

Each sum is taken over an `h`-element subset and counted once. The strict hypothesis
compares the bound with the least prime divisor of the group order. The classification
is Corollary 1.2 of the accompanying paper and includes Theorem 1.1.
-/

namespace RestrictedSumsets

universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Finite G]

/-- The restricted sumset bound in the strict range, including zero or all summands. -/
theorem lower_bound (X : Finset G) (h : ℕ) (hh : h ≤ X.card)
    (ht : h * (X.card - h) + 1 < (Nat.card G).minFac) :
    h * (X.card - h) + 1 ≤ ((X.powersetCard h).image (fun S => ∑ x ∈ S, x)).card := by
  sorry

/-- The corrected strict inverse theorem. Apart from progressions and the four-point
parallelograms, precisely two models occur up to translation and additive embedding.
They are zero and the nonzero squares modulo 11, and the nonzero squares modulo 17. -/
theorem classification (X : Finset G) (h : ℕ) (hh : 2 ≤ h) (hm : h + 2 ≤ X.card)
    (ht : h * (X.card - h) + 1 < (Nat.card G).minFac) :
    ((X.powersetCard h).image (fun S => ∑ x ∈ S, x)).card = h * (X.card - h) + 1 ↔
      (∃ a d : G, d ≠ 0 ∧ X = (Finset.range X.card).image (fun i => a + i • d)) ∨
      ((Nat.card G).minFac = 11 ∧ X.card = 6 ∧ h = 3 ∧
        ∃ (a : G) (φ : ZMod 11 →+ G), Function.Injective φ ∧
          X = (insert 0 ((Finset.univ.erase (0 : ZMod 11)).image (fun x => x * x))).image
            (fun i => a + φ i)) ∨
      ((Nat.card G).minFac = 17 ∧ X.card = 8 ∧ (h = 3 ∨ h = 5) ∧
        ∃ (a : G) (φ : ZMod 17 →+ G), Function.Injective φ ∧
          X = ((Finset.univ.erase (0 : ZMod 17)).image (fun x => x * x)).image
            (fun i => a + φ i)) ∨
      (X.card = 4 ∧ h = 2 ∧ ∃ a u v : G, X = {a, a + u, a + v, a + u + v}) := by
  sorry

/-- Count all equality sets, counting different translates separately (Corollary 7.1).
The term involving the number of solutions of `p • d = 0` counts the exceptional copies. -/
theorem count_by_h (A : Type u) [AddCommGroup A] [DecidableEq A] [Fintype A]
    (n h : ℕ) (hh : 2 ≤ h) (hm : h + 2 ≤ n)
    (ht : h * (n - h) + 1 < (Nat.card A).minFac) :
    let N := Fintype.card A
    let p := (Nat.card A).minFac
    let k := min h (n - h)
    let l := max h (n - h)
    (((Finset.univ : Finset A).powersetCard n).filter (fun X =>
      ((X.powersetCard h).image (fun S => ∑ x ∈ S, x)).card = h * (n - h) + 1)).card =
      if k = 2 ∧ l = 2 then N * ((N - 1) / 2).choose 2
      else N * (N - 1) / 2 +
        if (p = 11 ∧ k = 3 ∧ l = 3) ∨ (p = 17 ∧ k = 3 ∧ l = 5)
        then 2 * N * (((Finset.univ : Finset A).filter (fun d => p • d = 0)).card - 1) / (p - 1)
        else 0 := by
  sorry

/-- Maximum sets avoiding a sum of `h` distinct elements equal to zero (Corollary 8.1).
For every positive factorization of `p - 2` we give a sharp size bound, the full
list of attaining sets and their count. The centered progression has step two before
dilation, which gives the same family as arbitrary nonzero steps since `p` is odd. -/
theorem zero_divisors {p h t : ℕ} [Fact p.Prime]
    (hh : 1 ≤ h) (ht : 1 ≤ t) (hp : h * t + 2 = p) :
    let n := h + t
    let k := min h t
    let l := max h t
    let nonzero := Finset.univ.erase (0 : ZMod p)
    let squares := nonzero.image (fun x => x * x)
    let centered := (Finset.range n).image (fun i : ℕ => 2 * (i : ZMod p) - ((n - 1 : ℕ) : ZMod p))
    let dilates := fun B : Finset (ZMod p) => nonzero.image (fun a => B.image (fun x => a * x))
    let sums := fun X : Finset (ZMod p) => (X.powersetCard h).image (fun S => ∑ x ∈ S, x)
    let attaining := (Finset.univ.powersetCard n).filter (fun X => 0 ∉ sums X)
    (∀ X, 0 ∉ sums X → X.card ≤ n) ∧
    (∃ X : Finset (ZMod p), X.card = n ∧ 0 ∉ sums X) ∧
    (attaining =
      if k = 1 then {nonzero}
      else dilates centered ∪
        (if p = 11 ∧ k = 3 ∧ l = 3 then dilates (insert 0 squares)
         else if p = 17 ∧ k = 3 ∧ l = 5 then dilates squares
         else ∅)) ∧
    (attaining.card =
      if k = 1 then 1
      else (p - 1) / 2 +
        if (p = 11 ∧ k = 3 ∧ l = 3) ∨ (p = 17 ∧ k = 3 ∧ l = 5) then 2 else 0) := by
  sorry

end RestrictedSumsets
