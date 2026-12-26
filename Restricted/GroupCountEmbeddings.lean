module

public import Restricted.GroupCountSteps

@[expose] public section
/-!
# Pulling back representations of an embedded residue set

The first two indices 0 and 1 determine both parameters of a second
representation in the same embedded cyclic subgroup. This also excludes
a progression representation when the residue set is not a progression.
-/

namespace Restricted.Count
open Function Finset Orbits

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {q n : ℕ} {S T : Finset ℕ} {a b d e : G} {φ : ZMod q →+ G}

theorem positions_embedded (S : Finset ℕ) (a : G) (φ : ZMod q →+ G)
    (u v : ZMod q) :
    (positions S u v).image (fun w => a + φ w) =
      positions S (a + φ u) (φ v) := by
  unfold positions
  rw [image_image]
  refine image_congr fun i _ => ?_
  rw [comp_apply, map_add, map_nsmul, add_assoc]

theorem residue_embedded (S : Finset ℕ) (a : G) (φ : ZMod q →+ G) :
    (reduceMod q S).image (fun w => a + φ w) = positions S a (φ 1) := by
  rw [reduceMod,image_image,positions]
  refine image_congr fun i _ => ?_
  rw [comp_apply, ← map_nsmul, nsmul_eq_mul,mul_one]

theorem copy_eq_iff (hφ : Injective φ) (S T : Finset ℕ) (a : G) (u v : ZMod q) :
    positions T (a+φ u) (φ v) = positions S a (φ 1) ↔
    positions T u v = reduceMod q S := by
  rw [← positions_embedded,← residue_embedded]
  exact image_inj (show Injective (fun w => a+φ w) from
    fun _ _ h => hφ (add_left_cancel h))

theorem pullback (hφ : Injective φ) (h0 : 0 ∈ T) (h1 : 1 ∈ T)
    (he : e ≠ 0) (h : positions T b e = positions S a (φ 1)) :
    ∃ u v : ZMod q, v ≠ 0 ∧ b = a + φ u ∧ e = φ v ∧
      positions T u v = reduceMod q S := by
  have hb : b ∈ positions T b e :=
    mem_image.mpr ⟨0,h0,by simp⟩
  have hc : b+e ∈ positions T b e :=
    mem_image.mpr ⟨1,h1,by simp⟩
  rw [h,← residue_embedded] at hb hc
  obtain ⟨u,_,hu⟩ := mem_image.mp hb
  obtain ⟨w,_,hw⟩ := mem_image.mp hc
  have hv : e = φ (w-u) := by
    apply add_left_cancel (a := b)
    rw [map_sub,← hw,← hu,add_assoc,add_sub_cancel]
  refine ⟨u,w-u,fun hz => he (by rw [hv,hz,map_zero]),hu.symm,hv,?_⟩
  exact (copy_eq_iff hφ S T a u (w-u)).mp (by rw [hu,← hv,h])

variable [Fact q.Prime]

theorem embedded_card (hd : addOrderOf d = q) (a : G) (S : Finset ℕ) :
    (positions S a d).card = (reduceMod q S).card := by
  obtain ⟨φ,hφ,rfl⟩ := embedding_of_order d hd
  rw [← residue_embedded,card_image_of_injective _ (fun _ _ h => hφ (add_left_cancel h))]

theorem no_ap (hn : 2 ≤ n) (hs : ¬inOrbit (reduceMod q S) (range n))
    (a : G) (hd : addOrderOf d = q) : ¬ AP (positions S a d) n := by
  obtain ⟨φ,hφ,rfl⟩ := embedding_of_order d hd
  rintro ⟨b,e,he,h⟩
  obtain ⟨u,v,hv,_,_,hs'⟩ := pullback hφ
    (mem_range.mpr (by omega : 0 < n)) (mem_range.mpr (by omega : 1 < n)) he h.symm
  exact hs ⟨u,v,hv,hs'.symm⟩

end Restricted.Count
