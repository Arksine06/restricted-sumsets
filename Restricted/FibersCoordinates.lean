module

public import Restricted.Tuples

@[expose] public section
/-!
# Coordinates detecting a change in two positions

We use the alternating determinant of the indicated coordinate maps.
It vanishes as soon as an input slot is a basis vector whose index is
absent from the row. This criterion also works if another slot contains
an arbitrary vector.
-/

namespace Restricted.Projection.Tests
open Finset Function Module exteriorPower Wedge
noncomputable section

variable (K : Type*) [Field K] (n : ℕ) {k : ℕ}

def cov (a : ℕ) : Module.Dual K (Space K n) :=
  if h : a < n then LinearMap.proj (⟨a,h⟩ : Fin n) else 0

def coord (f : Fin k → ℕ) : Module.Dual K (ExtSpace K n k) :=
  alternatingMapToDual K (Space K n) k (cov K n ∘ f)

theorem cov_vec (a b : ℕ) (ha : a < n) :
    cov K n a (vec K n b) = if a=b then 1 else 0 := by
  rw [cov, dite_eq_left ha]
  exact vec_eval K n b ⟨a,ha⟩

theorem coord_diag {f : Fin k → ℕ} (hi : Injective f) (hb : ∀ i, f i < n) :
    coord K n f (pureV K n f) = 1 := by
  rw [coord, pureV, alternatingMapToDual_apply_ιMulti, ← Matrix.det_one (n := Fin k)]
  apply congrArg Matrix.det
  ext i j
  rw [Matrix.of_apply, comp_apply, comp_apply, cov_vec K n _ _ (hb j), Matrix.one_apply]
  simp only [hi.eq_iff, eq_comm]

theorem coord_slot {f : Fin k → ℕ} {x : Fin k → Space K n} {i : Fin k} {b : ℕ}
    (hx : x i = vec K n b) (hm : ∀ j, f j ≠ b) :
    coord K n f (ιMulti K k x) = 0 := by
  rw [coord, alternatingMapToDual_apply_ιMulti]
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  rw [Matrix.of_apply, comp_apply, hx]
  by_cases h : f j < n
  · rw [cov_vec K n _ _ h, ite_eq_right (hm j)]
  rw [cov, dite_eq_right h, LinearMap.zero_apply]

theorem coord_missing {f g : Fin k → ℕ} {i : Fin k} (h : ∀ j, f j ≠ g i) :
    coord K n f (pureV K n g) = 0 :=
  coord_slot K n (i := i) (x := vec K n ∘ g) rfl h

/-- An operator acting in only one slot cannot replace both missing labels. -/
theorem coord_rho {f g : Fin k → ℕ} {i j : Fin k} (hij : i ≠ j)
    (hi : ∀ b, f b ≠ g i) (hj : ∀ b, f b ≠ g j) (M : End K (Space K n)) :
    coord K n f (rho k M (pureV K n g)) = 0 := by
  rw [pureV, rho_apply, map_sum]
  refine sum_eq_zero (fun a _ => ?_)
  by_cases ha : i = a
  · exact coord_slot K n (i := j) (update_of_ne (by subst a; exact hij.symm) _ _) hj
  · exact coord_slot K n (i := i) (update_of_ne ha _ _) hi

/-- If one specified shift reaches the desired row, every other shift
leaves the old label in place and therefore contributes zero. -/
theorem coord_move {f g : Fin k → ℕ} {i : Fin k}
    (hm : ∀ j, f j ≠ g i) (he : update g i (g i + 1) = f)
    (hi : Injective f) (hb : ∀ j, f j < n) :
    coord K n f (rho k (J K n) (pureV K n g)) = 1 := by
  rw [shift_pure, map_sum, sum_eq_single_of_mem i (mem_univ _)]
  · rw [he, coord_diag K n hi hb]
  intro j _ hji
  apply coord_missing K n (i := i)
  rw [update_of_ne hji.symm]
  exact hm

end
end Restricted.Projection.Tests
