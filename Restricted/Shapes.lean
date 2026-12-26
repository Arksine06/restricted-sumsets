module

public import Restricted.Strict
public import Restricted.ZeroTables

@[expose] public section
/-!
# Classification in the square-set normalization

A copy of a residue set is a translate of its image under an injective
additive homomorphism. This is equivalent to choosing a step of the
prescribed order. The normalization is invariant under affine relabeling.
-/

namespace Restricted
open Finset Function Orbits
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A translate of an embedded copy of a subset of a prime field. -/
def affineCopy {q : ℕ} (B : Finset (ZMod q)) (X : Finset G) : Prop :=
  ∃ (a : G) (φ : ZMod q →+ G), Injective φ ∧ X = B.image (fun i => a + φ i)

/-- The three alternatives of Theorem 1.1 in their square-set formulation. -/
def classification (p k l : ℕ) (X : Finset G) : Prop :=
  AP X (k+l) ∨
    (p = 11 ∧ k = 3 ∧ l = 3 ∧ affineCopy B11 X) ∨
    (p = 17 ∧ k = 3 ∧ l = 5 ∧ affineCopy B17 X)

variable {q : ℕ} [Fact q.Prime]

omit [DecidableEq G] in
/-- The embedding with the specified generator. -/
theorem embedding_of_order (d : G) (hd : addOrderOf d = q) :
    ∃ φ : ZMod q →+ G, Injective φ ∧ φ 1 = d := by
  let φ : ZMod q →+ G := {
    toFun := fun i => i.val • d
    map_zero' := by simp
    map_add' := fun i j => by
      rw [← add_smul, nsmul_eq_nsmul_iff_modEq, hd, ← ZMod.natCast_eq_natCast_iff,
        Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] }
  refine ⟨φ, ?_, ?_⟩
  · intro i j he
    apply ZMod.val_injective q
    exact nsmul_injOn_Iio_addOrderOf (x := d) (by rw [hd]; exact i.val_lt)
      (by rw [hd]; exact j.val_lt) he
  · change (1 : ZMod q).val • d = d
    rw [ZMod.val_one, one_smul]

theorem affineCopy_reduce (X : Finset G) (S : Finset ℕ) :
    affineCopy (reduceMod q S) X ↔
      ∃ a d : G, addOrderOf d = q ∧ X = positions S a d := by
  have eq (a : G) (φ : ZMod q →+ G) :
      (reduceMod q S).image (fun i => a + φ i) = positions S a (φ 1) := by
    rw [reduceMod, image_image, positions]
    refine image_congr fun i _ => ?_
    change a + φ (i : ZMod q) = a + i • φ 1
    rw [← map_nsmul, nsmul_eq_mul, mul_one]
  constructor
  · rintro ⟨a,φ,hφ,rfl⟩
    refine ⟨a,φ 1,addOrderOf_eq_prime ?_ ?_,eq a φ⟩
    · rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
    · exact fun he => one_ne_zero (hφ (he.trans (map_zero φ).symm))
  · rintro ⟨a,d,hd,rfl⟩
    obtain ⟨φ,hφ,rfl⟩ := embedding_of_order d hd
    exact ⟨a,φ,hφ,(eq a φ).symm⟩

theorem affineCopy_change (X : Finset G) (B : Finset (ZMod q))
    (u v : ZMod q) (hu : u ≠ 0) :
    affineCopy (B.image fun i => u*i+v) X ↔ affineCopy B X := by
  have change_labels (C : Finset (ZMod q)) (w z : ZMod q) (hw : w ≠ 0) :
      affineCopy (C.image fun i => w*i+z) X → affineCopy C X := by
    rintro ⟨a,φ,hφ,rfl⟩
    refine ⟨a + φ z,φ.comp (AddMonoidHom.mulLeft w),
      fun _ _ h => mul_left_cancel₀ hw (hφ h),?_⟩
    rw [image_image]
    refine image_congr fun i _ => ?_
    change a + φ (w*i+z) = (a + φ z) + φ (w*i)
    rw [map_add, add_comm (φ (w*i)), add_assoc]
  refine ⟨change_labels B u v hu, ?_⟩
  intro h
  refine change_labels _ u⁻¹ (-(u⁻¹*v)) (inv_ne_zero hu) ?_
  rw [image_image]
  have e : (fun x : ZMod q => u⁻¹ * (u*x+v) + -(u⁻¹*v)) = id := by
    funext x
    rw [mul_add, inv_mul_cancel_left₀ hu, add_neg_cancel_right, id_eq]
  simp only [comp_def, e, image_id]
  exact h

theorem classification_iff_shapes (p k l : ℕ) (X : Finset G) :
    classification p k l X ↔ shapes p k l X := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h11 := affineCopy_reduce (q := 11) X Orbits.example11
  have h17 := affineCopy_reduce (q := 17) X Orbits.example17
  rw [square11.1, affineCopy_change X _ 2 5 (by decide)] at h11
  rw [square17.1, affineCopy_change X _ 3 7 (by decide)] at h17
  unfold classification shapes B11 B17
  rw [h11, h17]

end Restricted
