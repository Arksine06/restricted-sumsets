module

public import Restricted

public section

/-!
# Proofs of the four comparison statements

Expand the predicates of the proof library and replace the ordered pair of summand
counts by the equivalent conditions on the set size and the actual summand count.
-/

namespace RestrictedSumsets

universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Finite G]

/-- The restricted sumset bound in the strict range, including zero or all summands. -/
theorem lower_bound (X : Finset G) (h : ℕ) (hh : h ≤ X.card)
    (ht : h * (X.card - h) + 1 < (Nat.card G).minFac) :
    h * (X.card - h) + 1 ≤ ((X.powersetCard h).image (fun S => ∑ x ∈ S, x)).card := by
  exact Restricted.strict_lower X h hh ht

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
  change (Restricted.sums h X).card = _ ↔ _
  rw [Restricted.corrected_classification X h hh hm ht]
  let k := min h (X.card - h)
  let l := max h (X.card - h)
  have n : k + l = X.card := by omega
  have h11 : k = 3 ∧ l = 3 ↔ X.card = 6 ∧ h = 3 := by omega
  have h17 : k = 3 ∧ l = 5 ↔ X.card = 8 ∧ (h = 3 ∨ h = 5) := by omega
  have h4 : k = 2 ∧ l = 2 ↔ X.card = 4 ∧ h = 2 := by omega
  rw [Restricted.corrected, Restricted.classification, n, or_assoc, or_assoc]
  apply or_congr Iff.rfl
  apply or_congr
  · apply and_congr Iff.rfl
    rw [← and_assoc, h11, and_assoc]
    rfl
  · apply or_congr
    · apply and_congr Iff.rfl
      rw [← and_assoc, h17, and_assoc]
      rfl
    · rw [← and_assoc, h4, and_assoc]
      rfl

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
  exact Restricted.count_by_h A n h hh hm ht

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
  have result := Restricted.zero_divisors hh ht hp
  have data := Restricted.Zero.divisor_table hh ht hp
  let good := ((Finset.univ : Finset (ZMod p)).powersetCard (h + t)).filter
    (fun X => 0 ∉ Restricted.sums h X)
  have hg : good = Restricted.Zero.divisorFamily p h t := by
    ext X
    rw [data.member]
    simp only [good, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  refine ⟨result.1, result.2.1, hg.trans ?_, congrArg Finset.card hg |>.trans data.count⟩
  unfold Restricted.Zero.divisorFamily Restricted.Zero.family
  rw [show min h t + max h t = h + t by omega]
  rfl

end RestrictedSumsets
