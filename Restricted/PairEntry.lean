module

public import Restricted.PairEntryColumns
public import Restricted.PairRatio

@[expose] public section
/-!
# Two oriented coordinates of the recovery equation

The first variation has one term per wrapped index. On the final
homogeneous component both candidate terms may be included, since a
forbidden wrap would give two equal indices and hence a zero numerator.
-/

namespace Restricted.PairEntry
noncomputable section
open Module Wedge Recovery

variable (K : Type*) [Field K] {q : ℕ} [CharP K q]

theorem variation_coord {n d i j t : ℕ} (hn : 5 ≤ n)
    (hchar : 2*n-2 < q) (hd : 3 ≤ d) (hdn : d ≤ n)
    (hi : i < n) (hj : j < n) (hs : i+j+d = t+2) (hb : t+2 ≤ 2*n-2) :
    coord K n i j (variation (rho 2 (J K n)) (rho 2 (wrap K n d)) (botV K n 2) t) =
      contribution K n d t i j - contribution K n d t j i := by
  induction t generalizing i j with
  | zero => omega
  | succ t ih =>
    let X := ((rho 2 (J K n))^(t+1)) (botV K n 2)
    let Y := variation (rho 2 (J K n)) (rho 2 (wrap K n d)) (botV K n 2) t
    have h₀ : n < q := by omega
    have left :
        (if 0 < i then coord K n (i-1) j Y else 0) =
        (if 0 < i then contribution K n d t (i-1) j else 0) -
        (if 0 < i then contribution K n d t j (i-1) else 0) := by
      split
      · exact ih (by omega) hj (by omega) (by omega)
      · rw [sub_zero]
    have right :
        (if 0 < j then coord K n i (j-1) Y else 0) =
        (if 0 < j then contribution K n d t i (j-1) else 0) -
        (if 0 < j then contribution K n d t (j-1) i else 0) := by
      split
      · exact ih hi (by omega) (by omega) (by omega)
      · rw [sub_zero]
    have first :
        (if i=n-d then coord K n (n-1) j X else 0) =
        (if i=n-d then H K (t+1) (n-1) j else 0) := by
      split
      · exact power_coord K h₀ (by omega) hj (by omega)
      · rfl
    have second :
        (if j=n-d then coord K n i (n-1) X else 0) =
        -(if j=n-d then H K (t+1) (n-1) i else 0) := by
      split
      · rw [← H_flip]
        exact power_coord K h₀ hi (by omega) (by omega)
      · rw [neg_zero]
    rw [variation_step, map_add, coord_shift K n hi hj, coord_wrap K n hi hj,
      left, right, first, second,
      contribution_step K hchar hn hd hdn hs hb,
      contribution_step K hchar hn hd hdn (by omega : j+i+d=t+3) hb]
    abel

theorem coordinates (hq : q.Prime) {n d i j : ℕ} (hn : 5 ≤ n)
    (hchar : 2*(n-2)+1 < q) (hd : 3 ≤ d) (hdn : d ≤ n)
    (hi : i < n) (hj : j < n) (hs : i+j+d = 2*n-2) :
    let A := rho 2 (J K n)
    let D := rho 2 (wrap K n d)
    let v := botV K n 2
    ∃ r : ExtSpace K n 2 →ₗ[K] K,
      r ((A^(2*(n-2)-(d-1))) v) = H K (2*(n-2)-(d-1)) i j ∧
      r (variation A D v (2*(n-2))) =
        H K (2*(n-2)+1) (i+d) j + H K (2*(n-2)+1) i (j+d) := by
  have hq' := Ratio.char_bound hq hn hchar
  refine ⟨coord K n i j, power_coord K (by omega : n < q) hi hj (by omega), ?_⟩
  rw [variation_coord K hn hq' hd hdn hi hj (by omega) (by omega),
    contribution_final K hi hj hs, contribution_final K hj hi (by omega),
    sub_eq_add_neg, ← H_flip]

/-- An actual pair of linear functionals separating the two columns. -/
theorem minor_test (hq : q.Prime) {n d : ℕ} (hn : 5 ≤ n)
    (hchar : 2*(n-2)+1 < q) (hd : 3 ≤ d) (hdn : d ≤ n) :
    let A := rho 2 (J K n)
    let D := rho 2 (wrap K n d)
    let v := botV K n 2
    ∃ r t : ExtSpace K n 2 →ₗ[K] K,
      r ((A^(2*(n-2)-(d-1))) v) * t (variation A D v (2*(n-2))) ≠
      t ((A^(2*(n-2)-(d-1))) v) * r (variation A D v (2*(n-2))) := by
  obtain ⟨i,j,i',j',hi,hj,hs,hi',hj',hs',hne⟩ := pair_minor K hq hn hchar hd hdn
  obtain ⟨r,rx,ry⟩ := coordinates K hq hn hchar hd hdn hi hj hs
  obtain ⟨t,tx,ty⟩ := coordinates K hq hn hchar hd hdn hi' hj' hs'
  refine ⟨r,t,?_⟩
  rw [rx,ry,tx,ty]
  exact hne

end
end Restricted.PairEntry
