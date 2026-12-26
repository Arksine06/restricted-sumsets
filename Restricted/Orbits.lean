module

public import Restricted.OrbitsCoverage
public import Restricted.OrbitsTables

@[expose] public section
/-!
Classification in the exceptional prime fields. Every assertion uses
Restricted.sums, defined via card-constrained subsets of A.
-/
namespace Restricted.Orbits
open Finset

/-- A nonconstant affine map applied to a set of natural-number indices. -/
def inOrbit {p : ℕ} (A : Finset (ZMod p)) (S : Finset ℕ) : Prop :=
  ∃ a d : ZMod p, d ≠ 0 ∧ A = S.image (fun i : ℕ => a + i • d)

variable {p : ℕ} {A : Finset (ZMod p)}

theorem shift_missing (A : Finset (ZMod p)) (b : ZMod p)
    (hmiss : b + b + b ∉ sums 3 A) :
    0 ∉ sums 3 (A.image (fun x => x - b)) := by
  intro h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,he⟩ := mem_triples.mp h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  rw [sub_add_sub_comm, sub_add_sub_comm, sub_eq_zero] at he
  exact hmiss (mem_triples.mpr ⟨u,hu,v,hv,w,hw,fun e => hxy (congrArg (· - b) e),
    fun e => hxz (congrArg (· - b) e), fun e => hyz (congrArg (· - b) e),he⟩)

theorem unshift_orbit (b : ZMod p) {S : Finset ℕ}
    (h : inOrbit (A.image (fun x => x - b)) S) : inOrbit A S := by
  obtain ⟨a,d,hd,he⟩ := h
  refine ⟨b + a,d,hd,?_⟩
  have hh := congrArg (fun B : Finset (ZMod p) => B.image (fun x => b + x)) he
  simpa [image_image, Function.comp_def, add_assoc] using hh

/-- A non-full triple sumset is enough for the inverse implication. -/
theorem classify_of_normalized [NeZero p] {n : ℕ} {S E : Finset ℕ}
    (third : ∀ v : ZMod p, ∃ b : ZMod p, b + b + b = v)
    (tab : ∀ l ∈ zeroLists p n, inOrbit (points p l) S ∨ inOrbit (points p l) E)
    (hA : A.card = n) (hm : (sums 3 A).card < p) :
    inOrbit A S ∨ inOrbit A E := by
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
    (show (sums 3 A).card < (univ : Finset (ZMod p)).card by
      rw [card_univ, ZMod.card]; exact hm)
  obtain ⟨b,rfl⟩ := third v
  have hc : (A.image (fun x => x - b)).card = n := by
    rw [card_image_of_injective _ (show Function.Injective (fun x => x - b) from
        fun _ _ h => sub_left_injective h), hA]
  obtain ⟨l,hl,he⟩ := zero_complete hc (shift_missing A b hv)
  have horb := tab l hl
  rw [he] at horb
  exact horb.imp (unshift_orbit b) (unshift_orbit b)

theorem triple_affine_card [Fact p.Prime] (B : Finset (ZMod p))
    (a d : ZMod p) (hd : d ≠ 0) :
    (sums 3 (B.image (fun x => a + x*d))).card = (sums 3 B).card := by
  have hi (t : ZMod p) : Function.Injective (fun x => t + x*d) :=
    fun _ _ h => mul_right_cancel₀ hd (add_left_cancel h)
  have rearrange (x y z : ZMod p) :
      a + x*d + (a + y*d) + (a + z*d) = a+a+a + (x+y+z)*d := by
    simp only [add_mul]; ac_rfl
  have eq : sums 3 (B.image (fun x => a + x*d)) =
      (sums 3 B).image (fun v => a+a+a + v*d) := by
    ext v
    constructor
    · intro h
      obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,he⟩ := mem_triples.mp h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      rw [rearrange] at he
      refine mem_image.mpr ⟨u+w+t, mem_triples.mpr ⟨u,hu,w,hw,t,ht,?_,?_,?_,rfl⟩,he⟩
      · exact fun e => hxy (congrArg (fun x => a + x*d) e)
      · exact fun e => hxz (congrArg (fun x => a + x*d) e)
      · exact fun e => hyz (congrArg (fun x => a + x*d) e)
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_image.mp h
      obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,rfl⟩ := mem_triples.mp hv
      exact mem_triples.mpr ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,_,mem_image.mpr ⟨y,hy,rfl⟩,
        _,mem_image.mpr ⟨z,hz,rfl⟩, (hi a).ne hxy, (hi a).ne hxz, (hi a).ne hyz,
        rearrange x y z⟩
  rw [eq, card_image_of_injective _ (hi _)]

theorem card_of_orbit [Fact p.Prime] {S : Finset ℕ}
    (h : inOrbit A S) : (sums 3 A).card = (sums 3 (reduceMod p S)).card := by
  obtain ⟨a,d,hd,rfl⟩ := h
  simpa [reduceMod, image_image, Function.comp_def, nsmul_eq_mul] using
    triple_affine_card (reduceMod p S) a d hd

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

/-- Explicit witnesses (translation, multiplier) for the normalized outputs. -/
theorem normalized11 (l : List ℕ) (hl : l ∈ zeroLists 11 6) :
    inOrbit (points 11 l) (range 6) ∨ inOrbit (points 11 l) example11 := by
  rw [search11] at hl
  simp only [zero11, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · right; exact ⟨1,2,by decide +kernel,by decide +kernel⟩
  · right; exact ⟨6,1,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨9,3,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨1,4,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨6,2,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨4,5,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨3,1,by decide +kernel,by decide +kernel⟩

/-- The sharp classification at order 11, including both implications. -/
theorem classify11 (B : Finset (ZMod 11)) (hB : B.card = 6) :
    (sums 3 B).card = 10 ↔ inOrbit B (range 6) ∨ inOrbit B example11 := by
  constructor
  · intro he
    exact classify_of_normalized third11 normalized11 hB (by omega)
  · intro horb
    let : Fact (Nat.Prime 11) := ⟨by decide +kernel⟩
    rcases horb with h|h
    · exact (card_of_orbit h).trans ap11_card
    · exact (card_of_orbit h).trans ex11_card

/-- Explicit witnesses (translation, multiplier) for the normalized outputs. -/
theorem normalized17 (l : List ℕ) (hl : l ∈ zeroLists 17 8) :
    inOrbit (points 17 l) (range 8) ∨ inOrbit (points 17 l) example17 := by
  rw [search17] at hl
  simp only [zero17, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · left; exact ⟨15,3,by decide +kernel,by decide +kernel⟩
  · right; exact ⟨13,3,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨1,7,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨10,2,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨8,5,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨13,6,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨3,4,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨6,8,by decide +kernel,by decide +kernel⟩
  · right; exact ⟨10,1,by decide +kernel,by decide +kernel⟩
  · left; exact ⟨5,1,by decide +kernel,by decide +kernel⟩

/-- The sharp classification at order 17, including both implications. -/
theorem classify17 (B : Finset (ZMod 17)) (hB : B.card = 8) :
    (sums 3 B).card = 16 ↔ inOrbit B (range 8) ∨ inOrbit B example17 := by
  constructor
  · intro he
    exact classify_of_normalized third17 normalized17 hB (by omega)
  · intro horb
    let : Fact (Nat.Prime 17) := ⟨by decide +kernel⟩
    rcases horb with h|h
    · exact (card_of_orbit h).trans ap17_card
    · exact (card_of_orbit h).trans ex17_card

end Restricted.Orbits
