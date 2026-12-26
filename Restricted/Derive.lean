module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Algebra.Module.End

@[expose] public section
/-! Simultaneous first derivative of an alternating map in all positions. -/
namespace Restricted.Wedge
noncomputable section
open Finset Function Module

variable {K V N : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup N] [Module K N] {k : ℕ}

def subAt (M : End K V) (x : Fin k → V) (i : Fin k) : Fin k → V :=
  update x i (M (x i))

theorem subAt_comm (M R : End K V) (x : Fin k → V) (i j : Fin k) (h : i ≠ j) :
    subAt M (subAt R x i) j = subAt R (subAt M x j) i := by
  simp only [subAt, update_of_ne h, update_of_ne h.symm, update_comm h]

theorem subAt_same (M R : End K V) (x : Fin k → V) (i : Fin k) :
    subAt M (subAt R x i) i = subAt (M*R) x i := by
  simp only [subAt, update_self, update_idem, mul_apply_eq_comp]

theorem pairs (A : V [⋀^Fin k]→ₗ[K] N) (M : End K V) (x : Fin k → V)
    (i j : Fin k) (he : x i = x j) (h : i ≠ j) :
    A (subAt M x i) + A (subAt M x j) = 0 := by
  have eq : subAt M x i ∘ Equiv.swap i j = subAt M x j := by
    funext u
    by_cases hi : u = i
    · subst u
      simp [subAt,h,h.symm,he]
    by_cases hj : u = j
    · subst u
      simp [subAt,he]
    simp [subAt,Equiv.swap_apply_of_ne_of_ne hi hj, hi, hj]
  rw [← eq, A.map_swap _ h, add_neg_cancel]

def derive (M : End K V) (A : V [⋀^Fin k]→ₗ[K] N) : V [⋀^Fin k]→ₗ[K] N where
  toFun x := ∑ i, A (subAt M x i)
  map_update_add' := by
    let dec : DecidableEq (Fin k) := inferInstance
    intro d x j a b
    have e : d = dec := Subsingleton.elim _ _
    subst d
    unfold dec
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : j = i
    · subst i
      simp only [subAt, update_self, update_idem, map_add, A.map_update_add]
    simp only [subAt, update_of_ne (Ne.symm h), update_comm h, A.map_update_add]
  map_update_smul' := by
    let dec : DecidableEq (Fin k) := inferInstance
    intro d x j c a
    have e : d = dec := Subsingleton.elim _ _
    subst d
    unfold dec
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : j = i
    · subst i
      simp only [subAt, update_self, update_idem, map_smul, A.map_update_smul, RingHom.id_apply]
    simp only [subAt, update_of_ne (Ne.symm h), update_comm h, A.map_update_smul,
      RingHom.id_apply]
  map_eq_zero_of_eq' x i j he h := by
    rw [← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ _ (mem_erase.mpr ⟨h.symm, mem_univ j⟩), ← add_assoc,
      pairs A M x i j he h, zero_add]
    apply sum_eq_zero
    intro a ha
    obtain ⟨hj,hi,_⟩ := show a ≠ j ∧ a ≠ i ∧ a ∈ univ by simpa only [mem_erase] using ha
    exact A.map_eq_zero_of_eq _ (by simp [subAt, hi.symm, hj.symm, he]) h

def derivative (A : V [⋀^Fin k]→ₗ[K] N) : End K V →ₗ[K] V [⋀^Fin k]→ₗ[K] N where
  toFun M := derive M A
  map_add' M R := by
    ext x
    change (∑ i, A (subAt (M+R) x i)) =
      (∑ i, A (subAt M x i)) + ∑ i, A (subAt R x i)
    simp [subAt, A.map_update_add, sum_add_distrib]
  map_smul' c M := by
    ext x
    change (∑ i, A (subAt (c • M) x i)) = c • ∑ i, A (subAt M x i)
    simp [subAt, A.map_update_smul, smul_sum]

theorem derivative_apply (A : V [⋀^Fin k]→ₗ[K] N) (M : End K V) (x : Fin k → V) :
    derivative A M x = ∑ i, A (subAt M x i) := rfl

end
end Restricted.Wedge
