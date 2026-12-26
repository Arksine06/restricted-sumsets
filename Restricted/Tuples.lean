module

public import Restricted.Wedge
public import Restricted.Shift
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section
/-! Tuple coordinates for the exterior power. -/
namespace Restricted.Wedge
open Finset Function Module exteriorPower
noncomputable section

variable (K : Type*) [Field K] (n : ℕ) {k : ℕ}

abbrev ExtSpace (K : Type*) [Field K] (n k : ℕ) := ⋀[K]^k (Space K n)

def pureV (f : Fin k → ℕ) : ExtSpace K n k :=
  ιMulti K k (vec K n ∘ f)

def botV (k : ℕ) : ExtSpace K n k := pureV K n (fun i : Fin k => i.val)

def degree (f : Fin k → ℕ) : ℤ := (∑ i, (f i : ℤ)) - ∑ i : Fin k, (i.val : ℤ)

def row (s : Set.powersetCard (Fin n) k) (i : Fin k) : ℕ :=
  (Set.powersetCard.ofFinEmbEquiv.symm s i).val

theorem row_mono (s : Set.powersetCard (Fin n) k) : StrictMono (row n s) :=
  fun _ _ h => (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono h

theorem row_lt (s : Set.powersetCard (Fin n) k) (i : Fin k) : row n s i < n :=
  (Set.powersetCard.ofFinEmbEquiv.symm s i).isLt

def eb (k : ℕ) := (Pi.basisFun K (Fin n)).exteriorPower k

theorem eb_apply (s : Set.powersetCard (Fin n) k) :
    eb K n k s = pureV K n (row n s) := by
  rw [eb, basis_apply, ιMulti_family, pureV]
  congr 1
  funext i
  exact (vec_lt K n (row_lt n s i)).symm

theorem row_exists {f : Fin k → ℕ} (hs : StrictMono f) (hb : ∀ i, f i < n) :
    ∃ s : Set.powersetCard (Fin n) k, row n s = f := by
  let g : Fin k ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun i => (⟨f i,hb i⟩ : Fin n)) (fun _ _ h => hs h)
  refine ⟨Set.powersetCard.ofFinEmbEquiv g, ?_⟩
  funext i
  simp only [row, Equiv.symm_apply_apply]
  rfl

theorem pure_ne_zero {f : Fin k → ℕ} (hs : StrictMono f) (hb : ∀ i, f i < n) :
    pureV K n f ≠ 0 := by
  obtain ⟨s,rfl⟩ := row_exists n hs hb
  rw [← eb_apply]
  exact (eb K n k).ne_zero s

theorem bot_ne_zero (h : k ≤ n) : botV K n k ≠ 0 :=
  pure_ne_zero K n (fun _ _ h => h) (fun i => i.isLt.trans_le h)

theorem pure_collision {f : Fin k → ℕ} (h : ¬ Injective f) : pureV K n f = 0 :=
  (ιMulti K k).map_eq_zero_of_not_injective _ fun hin => h (Injective.of_comp hin)

theorem pure_out {f : Fin k → ℕ} {i : Fin k} (hi : n ≤ f i) : pureV K n f = 0 :=
  (ιMulti K k).map_coord_zero i (vec_ge K n hi)

theorem pure_perm (f : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    pureV K n (f ∘ σ) = ((σ.sign : ℤ) : K) • pureV K n f := by
  unfold pureV
  rw [← Function.comp_assoc]
  exact (ιMulti K k).map_perm ..

theorem pure_ext {N : Type*} [AddCommGroup N] [Module K N]
    {R T : ExtSpace K n k →ₗ[K] N}
    (he : ∀ f : Fin k → ℕ, StrictMono f → (∀ i, f i < n) → R (pureV K n f) = T (pureV K n f)) :
    R = T := by
  apply (eb K n k).ext
  intro s
  rw [eb_apply]
  exact he _ (row_mono _ s) (row_lt _ s)

theorem pure_update (f : Fin k → ℕ) (i : Fin k) (a : ℕ) :
    ιMulti K k (update (vec K n ∘ f) i (vec K n a)) = pureV K n (update f i a) := by
  rw [pureV,comp_update]

theorem shift_pure (f : Fin k → ℕ) :
    rho k (J K n) (pureV K n f) = ∑ i, pureV K n (update f i (f i + 1)) := by
  rw [pureV, rho_apply]
  apply sum_congr rfl
  intro i _
  rw [Function.comp_apply, J_vec, pure_update]

theorem unit_pure (f : Fin k → ℕ) (hb : ∀ i, f i < n) (a b : ℕ) :
    rho k (E K n a b) (pureV K n f) =
    ∑ i, if f i = b then pureV K n (update f i a) else 0 := by
  rw [pureV, rho_apply]
  apply sum_congr rfl
  intro i _
  rw [Function.comp_apply, E_vec K n _ _ (hb i)]
  split
  · exact pure_update _ _ _ _ _
  · exact (ιMulti K k).map_update_zero _ _

theorem degree_update (f : Fin k → ℕ) (i : Fin k) (a : ℕ) :
    degree (update f i a) = degree f - f i + a := by
  unfold degree
  rw [← add_sum_erase _ (fun j => (↑(update f i a j) : ℤ)) (mem_univ i),
    ← add_sum_erase _ (fun j => (f j : ℤ)) (mem_univ i),update_self]
  have hh : (∑ j ∈ univ.erase i, (↑(update f i a j) : ℤ)) =
      ∑ j ∈ univ.erase i, (f j : ℤ) :=
    sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [hh]
  omega

end
end Restricted.Wedge
