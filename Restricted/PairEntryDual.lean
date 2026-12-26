module

public import Restricted.PairEntryBase
public import Mathlib.Tactic.FinCases

@[expose] public section
/-!
# Oriented coordinates for two exterior factors

Keeping the orientation rather than sorting each pair lets the same
identities handle repeated and reversed coordinates.
-/

namespace Restricted.PairEntry
noncomputable section
open Function Module exteriorPower Wedge

section Pair
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def alternatingPair (a b : V →ₗ[K] K) : V [⋀^Fin 2]→ₗ[K] K where
  toFun f := a (f 0) * b (f 1) - b (f 0) * a (f 1)
  map_update_add' := by
    let dec : DecidableEq (Fin 2) := inferInstance
    intro d f j x y
    have e : d = dec := Subsingleton.elim _ _
    subst d
    unfold dec
    fin_cases j <;> simp <;> ring
  map_update_smul' := by
    let dec : DecidableEq (Fin 2) := inferInstance
    intro d f j c x
    have e : d = dec := Subsingleton.elim _ _
    subst d
    unfold dec
    fin_cases j <;> simp <;> ring
  map_eq_zero_of_eq' := by
    intro f i j he hn
    have ht : f 0 = f 1 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rw [ht, mul_comm, sub_self]

def form (a b : V →ₗ[K] K) : (⋀[K]^2 V) →ₗ[K] K :=
  alternatingMapLinearEquiv (alternatingPair a b)

theorem form_apply (a b : V →ₗ[K] K) (f : Fin 2 → V) :
    form a b (ιMulti K 2 f) = a (f 0) * b (f 1) - b (f 0) * a (f 1) :=
  alternatingMapLinearEquiv_apply_ιMulti (alternatingPair a b) f

theorem form_action (a b : V →ₗ[K] K) (M : End K V) (x : ⋀[K]^2 V) :
    form a b (rho 2 M x) = form (a.comp M) b x + form a (b.comp M) x := by
  suffices h : (form a b).comp (rho 2 M) = form (a.comp M) b + form a (b.comp M) from
    DFunLike.congr_fun h x
  apply lift_ext
  intro f
  rw [LinearMap.comp_apply, rho_apply, Fin.sum_univ_two, map_add, LinearMap.add_apply]
  simp [form_apply]
  ring

@[simp] theorem form_zero_left (a : V →ₗ[K] K) : form 0 a = 0 := by
  apply lift_ext
  intro f
  simp [form_apply]

@[simp] theorem form_zero_right (a : V →ₗ[K] K) : form a 0 = 0 := by
  apply lift_ext
  intro f
  simp [form_apply]

end Pair

variable (K : Type*) [Field K] (n : ℕ)

def read (i : ℕ) : Space K n →ₗ[K] K :=
  if h : i < n then LinearMap.proj (⟨i,h⟩ : Fin n) else 0

theorem read_vec {i : ℕ} (hi : i < n) (j : ℕ) :
    read K n i (vec K n j) = if i = j then 1 else 0 := by
  rw [read, dite_eq_left hi]
  exact vec_eval K n j ⟨i,hi⟩

theorem read_shift {i : ℕ} (hi : i < n) :
    (read K n i).comp (J K n) = if 0 < i then read K n (i-1) else 0 := by
  apply (Pi.basisFun K (Fin n)).ext
  intro r
  rw [← vec_lt K n r.isLt, LinearMap.comp_apply, J_vec, read_vec K n hi]
  split
  · rename_i e
    rw [ite_eq_left (by omega), read_vec K n (by omega), ite_eq_left (by omega)]
  · rename_i e
    split
    · rw [read_vec K n (by omega), ite_eq_right (by omega)]
    · rfl

theorem read_unit {i b : ℕ} (hi : i < n) (a : ℕ) (hb : b < n) :
    (read K n i).comp (E K n a b) = if i=a then read K n b else 0 := by
  apply (Pi.basisFun K (Fin n)).ext
  intro r
  rw [← vec_lt K n r.isLt, LinearMap.comp_apply, E_vec K n _ _ r.isLt]
  by_cases h : r.val = b
  · rw [ite_eq_left h, read_vec K n hi]
    split
    · rw [read_vec K n hb, ite_eq_left h.symm]
    · rfl
  · rw [ite_eq_right h, map_zero]
    split
    · rw [read_vec K n hb, ite_eq_right (Ne.symm h)]
    · rfl

def coord (i j : ℕ) : ExtSpace K n 2 →ₗ[K] K := form (read K n i) (read K n j)

theorem coord_bot {i j : ℕ} (hi : i < n) (hj : j < n) :
    coord K n i j (botV K n 2) =
      (if i=0 then 1 else 0) * (if j=1 then 1 else 0) -
      (if j=0 then 1 else 0) * (if i=1 then 1 else 0) := by
  rw [coord, botV, pureV, form_apply]
  simp only [comp_apply, read_vec K n hi, read_vec K n hj]
  rfl

theorem coord_shift {i j : ℕ} (hi : i < n) (hj : j < n) (x : ExtSpace K n 2) :
    coord K n i j (rho 2 (J K n) x) =
      (if 0 < i then coord K n (i-1) j x else 0) +
      (if 0 < j then coord K n i (j-1) x else 0) := by
  rw [coord, form_action, read_shift K n hi, read_shift K n hj]
  split_ifs <;> simp [coord]

theorem coord_wrap {i j : ℕ} (hi : i < n) (hj : j < n) (d : ℕ) (x : ExtSpace K n 2) :
    coord K n i j (rho 2 (wrap K n d) x) =
      (if i=n-d then coord K n (n-1) j x else 0) +
      (if j=n-d then coord K n i (n-1) x else 0) := by
  have hb : n-1<n := by omega
  rw [coord, form_action, wrap, read_unit K n hi _ hb, read_unit K n hj _ hb]
  split_ifs <;> simp [coord]

end
end Restricted.PairEntry
