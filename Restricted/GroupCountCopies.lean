module

public import Restricted.GroupCountAP
public import Restricted.GroupCountEmbeddings

@[expose] public section
/-!
# Counting affine copies without choosing cyclic subgroups

For a normalized pattern S containing 0 and 1 the map from starts and
nonzero q-torsion steps to copies of S has constant fiber size, equal to
the order of the affine stabilizer of S over the prime field.
-/

namespace Restricted
open Finset Function Orbits

def primeTorsion (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G] (q : ℕ) :
    Finset G := univ.filter fun d => q • d = 0

namespace Count

variable (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]

def copyParams (q : ℕ) : Finset (G × G) := univ ×ˢ ((primeTorsion G q).erase 0)

def copies (q : ℕ) (S : Finset ℕ) : Finset (Finset G) :=
  (copyParams G q).image (fun z => positions S z.1 z.2)

def stabilizer (q : ℕ) [NeZero q] (S : Finset ℕ) : Finset (ZMod q × ZMod q) :=
  (apParams (ZMod q)).filter (fun z => positions S z.1 z.2 = reduceMod q S)

variable {G} {q n : ℕ} {S : Finset ℕ} {a b d e : G}

theorem mem_copyParams {z : G × G} :
    z ∈ copyParams G q ↔ z.2 ≠ 0 ∧ q • z.2 = 0 := by
  simp [copyParams,primeTorsion]

theorem card_copyParams (q : ℕ) :
    (copyParams G q).card = Fintype.card G * ((primeTorsion G q).card - 1) := by
  have hz : (0 : G) ∈ primeTorsion G q := by simp [primeTorsion]
  rw [copyParams,card_product,card_erase_of_mem hz,card_univ]

variable [Fact q.Prime]

theorem mem_order {z : G × G} : z ∈ copyParams G q ↔ addOrderOf z.2 = q := by
  rw [mem_copyParams,addOrderOf_eq_prime_iff,and_comm]

theorem mem_copies {X : Finset G} :
    X ∈ copies G q S ↔ ∃ a d : G, addOrderOf d = q ∧ X = positions S a d := by
  constructor
  · intro hx
    obtain ⟨z,hz,he⟩ := mem_image.mp hx
    exact ⟨z.1,z.2,mem_order.mp hz,he.symm⟩
  · rintro ⟨a,d,hd,he⟩
    exact mem_image.mpr ⟨(a,d),mem_order.mpr hd,he.symm⟩

theorem copies_card_each {X : Finset G} (hx : X ∈ copies G q S) :
    X.card = (reduceMod q S).card := by
  obtain ⟨a,d,hd,rfl⟩ := mem_copies.mp hx
  exact embedded_card hd _ _

theorem copies_disjoint (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]
    (hn : 2 ≤ n) (hs : ¬inOrbit (reduceMod q S) (range n)) :
    Disjoint (progressions G n) (copies G q S) := by
  apply disjoint_left.mpr
  intro X hX hx
  obtain ⟨a,d,hd,rfl⟩ := mem_copies.mp hx
  exact no_ap hn hs a hd (mem_progressions.mp hX)

theorem copy_fiber (h0 : 0 ∈ S) (h1 : 1 ∈ S) (a : G)
    {φ : ZMod q →+ G} (hφ : Injective φ) :
    ((copyParams G q).filter fun z => positions S z.1 z.2 = positions S a (φ 1)) =
      (stabilizer q S).image (fun z => (a + φ z.1, φ z.2)) := by
  ext ⟨b,e⟩
  constructor
  · intro h
    obtain ⟨he,hh⟩ := mem_filter.mp h
    obtain ⟨u,v,hv,hu,he',hc⟩ := pullback hφ h0 h1 (mem_copyParams.mp he).1 hh
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_apParams.mpr hv,hc⟩,
      Prod.ext hu.symm he'.symm⟩
  · intro h
    obtain ⟨⟨u,v⟩,hz,hh⟩ := mem_image.mp h
    change (a+φ u,φ v) = (b,e) at hh
    obtain ⟨rfl,rfl⟩ := Prod.mk.injEq .. |>.mp hh
    obtain ⟨hm,hc⟩ := mem_filter.mp hz
    have hv : v ≠ 0 := mem_apParams.mp hm
    refine mem_filter.mpr ⟨mem_copyParams.mpr ⟨?_,?_⟩,(copy_eq_iff hφ S S a u v).mpr hc⟩
    · exact fun he => hv (hφ (he.trans (map_zero _).symm))
    · change q • φ v = 0
      rw [← map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul,map_zero]

theorem copies_card (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]
    (h0 : 0 ∈ S) (h1 : 1 ∈ S) (hs : 2 * (stabilizer q S).card = q-1) :
    (copies G q S).card = 2 * Fintype.card G * ((primeTorsion G q).card - 1) / (q-1) := by
  have hm : (copies G q S).card * (stabilizer q S).card = (copyParams G q).card := by
    apply constant_fibers
    rintro ⟨a,d⟩ h
    obtain ⟨φ,hφ,rfl⟩ := embedding_of_order d (mem_order.mp h)
    rw [copy_fiber h0 h1 a hφ, card_image_of_injective]
    intro x y he
    exact Prod.ext (hφ (add_left_cancel (congrArg Prod.fst he))) (hφ (congrArg Prod.snd he))
  rw [card_copyParams] at hm
  have hp := (Fact.out : q.Prime).one_lt
  calc
    _ = (copies G q S).card * (q-1) / (q-1) :=
      (Nat.mul_div_cancel _ (by omega : 0 < q-1)).symm
    _ = _ := by
      congr 1
      rw [← hs, show 2 * Fintype.card G * ((primeTorsion G q).card - 1) =
        2 * (Fintype.card G * ((primeTorsion G q).card - 1)) by ring, ← hm]
      ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem stab11 : 2 * (stabilizer 11 Orbits.example11).card = 11-1 := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem stab17 : 2 * (stabilizer 17 Orbits.example17).card = 17-1 := by decide +kernel

end Count
end Restricted
