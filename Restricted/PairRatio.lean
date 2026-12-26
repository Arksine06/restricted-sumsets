module

public import Restricted.PairRatioCases

@[expose] public section
/-! Two oriented coordinates separate the columns for two summands.
Use the coordinate (n-d,n-2) as an anchor in both ranges. Proportionality
with that coordinate would force one of the two impossible systems. -/

namespace Restricted.PairEntry

theorem pair_minor (K : Type*) [Field K] {q : ℕ} [CharP K q] (hq : q.Prime)
    {n d : ℕ} (hn : 5 ≤ n) (hchar : 2*(n-2)+1 < q) (hd : 3 ≤ d) (hdn : d ≤ n) :
    ∃ i j i' j' : ℕ, i < n ∧ j < n ∧ i+j+d = 2*n-2 ∧
      i' < n ∧ j' < n ∧ i'+j'+d = 2*n-2 ∧
      H K (2*(n-2)-(d-1)) i j *
        (H K (2*(n-2)+1) (i'+d) j' + H K (2*(n-2)+1) i' (j'+d)) ≠
      H K (2*(n-2)-(d-1)) i' j' *
        (H K (2*(n-2)+1) (i+d) j + H K (2*(n-2)+1) i (j+d)) := by
  have hq' := Ratio.char_bound hq hn hchar
  let t := 2*(n-2)-(d-1)
  let m := 2*(n-2)+1
  let a := H K m (n-d+d) (n-2) + H K m (n-d) (n-2+d)
  let b := H K t (n-d) (n-2)
  have hb : b ≠ 0 := by
    unfold b H
    exact div_ne_zero (mul_ne_zero (factorial_unit K (q := q) (by unfold t; omega))
      (Ratio.sub_nz K q (n-2) (n-d) (by omega) (by omega)))
      (mul_ne_zero (factorial_unit K (q := q) (by omega)) (factorial_unit K (q := q) (by omega)))
  by_contra hnz
  have hr (i j : ℕ) (hi : i < n) (hj : j < n) (hs : i+j+d = 2*n-2) :
      a * H K t i j = b * (H K m (i+d) j + H K m i (j+d)) := by
    by_contra he
    rw [mul_comm a] at he
    exact hnz ⟨i,j,n-d,n-2,hi,hj,hs,by omega,by omega,by omega,he⟩
  let S := Ratio.of_rows hn hq' hdn a b hb hr
  rcases hdn.eq_or_lt with h|h
  · subst d
    exact Ratio.no_boundary hn hq' S
  · exact Ratio.no_interior hn hq' hd h S

end Restricted.PairEntry
