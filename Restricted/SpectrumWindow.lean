module

public import Restricted.SpectrumJordan
public import Restricted.RecoveryEigen
public import Restricted.Progressions

@[expose] public section
/-!
# Distinct indices and spectral sums
-/

namespace Restricted.Spectrum
open Finset Module Function Recovery

variable {k l n : ℕ}

/-- Degree window for a tuple in a k by l rectangle. -/
theorem index_window (t : Fin k → Fin (k+l)) (ht : Injective t) :
    tri k ≤ ∑ i, (t i).val ∧ (∑ i, (t i).val) ≤ tri k+k*l := by
  let g := fun i => (t i).val
  have hi : Injective g := fun _ _ h => ht (Fin.ext h)
  apply (idx_bounds k l _).mp
  refine mem_image.mpr ⟨univ.image g, mem_powersetCard.mpr ⟨?_,?_⟩, ?_⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact mem_range.mpr (t i).isLt
  · rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  · rw [sum_image hi.injOn]

/-- Incrementing one index adds one to the degree, even if a collision results. -/
theorem index_increment (t : Fin k → Fin n) (j : Fin k) (h : (t j).val+1 < n) :
    (∑ i, (update t j (⟨(t j).val+1,h⟩ : Fin n) i).val) =
    (∑ i, (t i).val) + 1 := by
  change (∑ i, (Fin.val ∘ update t j (⟨(t j).val+1,h⟩ : Fin n)) i) =
    (∑ i, (Fin.val ∘ t) i) + 1
  rw [comp_update, sum_update_of_mem (mem_univ j), sdiff_singleton_eq_erase,
    ← add_sum_erase univ (Fin.val ∘ t) (mem_univ j), comp_apply]
  change ((t j).val + 1) + _ = _
  omega

variable {F K V : Type*} [Field F] [Field K] [AddCommGroup V] [Module K V]

/-- Group eigenvectors by the values of their eigenvalues. -/
theorem spectral_of_basis [DecidableEq F] {I : Type*} [Fintype I]
    (ι : F →+* K) (Y : Finset F) (Z : End K V) (B : Basis I K V) (μ : I → F)
    (hy : ∀ i, μ i ∈ Y) (he : ∀ i, Z (B i) = ι (μ i) • B i)
    (v : V) : Spectral ι Y Z v := by
  let f := fun i => B.repr v i • B i
  refine ⟨fun y => ∑ i ∈ univ.filter (fun i => μ i = y), f i, ?_, ?_⟩
  · rw [sum_fiberwise_of_maps_to (g := μ) (fun i _ => hy i) f, B.sum_repr]
  · intro y _
    rw [map_sum, Finset.smul_sum]
    refine sum_congr rfl fun i hi => ?_
    unfold f
    rw [map_smul, he, (mem_filter.mp hi).2, smul_comm]

/-- A tuple of distinct labels produces a genuine sum of k distinct elements. -/
theorem tuple_sum [DecidableEq F] (x : ℕ → F) (hi : Set.InjOn x (range n))
    (t : Fin k → Fin n) (ht : Injective t) :
    ∑ i, x (t i).val ∈ sums k ((range n).image x) := by
  let g := fun i => x (t i).val
  have hg : Injective g := fun u v h => ht (Fin.ext (hi (mem_range.mpr (t u).isLt)
    (mem_range.mpr (t v).isLt) h))
  refine mem_image.mpr ⟨univ.image g, mem_powersetCard.mpr ⟨?_,?_⟩, ?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨(t i).val, mem_range.mpr (t i).isLt, rfl⟩
  · rw [card_image_of_injective _ hg, card_univ, Fintype.card_fin]
  · rw [sum_image hg.injOn]

end Restricted.Spectrum
