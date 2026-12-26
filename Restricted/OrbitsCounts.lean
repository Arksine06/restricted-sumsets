module

public import Restricted.OrbitsNormal

@[expose] public section
/-!
Exact counts. The missing residue uniquely determines the translation
of a normalized extremizer. We count sets, without ordering their entries.
-/
namespace Restricted.Orbits

open Finset
variable {p : ℕ} {n : ℕ}

def shift (b : ZMod p) (C : Finset (ZMod p)) := C.image (fun x => x + b)

theorem shift_back (b : ZMod p) (C : Finset (ZMod p)) :
    shift (-b) (shift b C) = C := by
  simp [shift, image_image, Function.comp_def]

theorem shift_card (b : ZMod p) (C : Finset (ZMod p)) :
    (shift b C).card = C.card :=
  card_image_of_injective C (fun _ _ h => add_right_cancel h)

theorem shift_shape (b : ZMod p) (C : Finset (ZMod p)) (S : Finset ℕ)
    (ho : inOrbit C S) : inOrbit (shift b C) S := by
  obtain ⟨a,d,hd,rfl⟩ := ho
  refine ⟨a + b,d,hd,?_⟩
  simp only [shift, image_image, Function.comp_def, add_right_comm a _ b]

theorem shift_hole (b : ZMod p) {C : Finset (ZMod p)} (hz : 0 ∉ sums 3 C) :
    b+b+b ∉ sums 3 (shift b C) := by
  intro h
  obtain ⟨x,hx,y,hy,z,hz',hxy,hxz,hyz,he⟩ := mem_triples.mp h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz'
  have rr : u+b + (v+b) + (w+b) = (u+v+w) + (b+b+b) := by ac_rfl
  rw [rr] at he
  apply hz
  exact mem_triples.mpr ⟨_,hu,_,hv,_,hw,fun e => hxy (congrArg (· + b) e),
    fun e => hxz (congrArg (· + b) e),fun e => hyz (congrArg (· + b) e),
    add_right_cancel (he.trans (zero_add _).symm)⟩

variable [NeZero p] {rows : List (List ℕ)}

theorem mem_normal (tree : zeroLists p n = rows) (sound : good p n rows = true)
    (X : Finset (ZMod p)) :
    X ∈ normalizedSets p rows ↔ X.card = n ∧ 0 ∉ sums 3 X := by
  constructor
  · intro hx
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    exact of_decide_eq_true (List.all_eq_true.mp sound l (List.mem_toFinset.mp hl))
  · rintro ⟨hc,hz⟩
    obtain ⟨l,hl,he⟩ := zero_complete hc hz
    rw [tree] at hl
    exact mem_image.mpr ⟨l,List.mem_toFinset.mpr hl,he⟩

/-- Subsets of size n whose restricted triple sumset misses exactly one value. -/
def extremizers (p n : ℕ) [NeZero p] : Finset (Finset (ZMod p)) :=
  (powersetCard n univ).filter (fun A => (sums 3 A).card = p-1)

theorem mem_extremizers (X : Finset (ZMod p)) :
    X ∈ extremizers p n ↔ X.card = n ∧ (sums 3 X).card = p-1 := by
  simp [extremizers]

private theorem unique_hole {B : Finset (ZMod p)} (hc : B.card = p-1)
    {u v : ZMod p} (hu : u ∉ B) (hv : v ∉ B) : u = v := by
  have eq : B = univ.erase u := by
    apply eq_of_subset_of_card_le
    · exact fun x hx => mem_erase.mpr ⟨fun e => hu (e ▸ hx),mem_univ _⟩
    · rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card, hc]
  by_contra h
  exact hv (eq.symm ▸ mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩)

/-- Every translation-invariant family of extremizers has exactly p times
as many elements as its subfamily missing zero. -/
theorem count_shifts (tree : zeroLists p n = rows) (sound : good p n rows = true)
    (sharp : ∀ X : Finset (ZMod p), X.card = n →
      (sums 3 X).card < p → (sums 3 X).card = p-1)
    (third : ∀ x : ZMod p, ∃ b : ZMod p, b+b+b = x)
    (P : Finset (ZMod p) → Prop) [DecidablePred P]
    (hP : ∀ b C, P C → P (shift b C)) :
    ((extremizers p n).filter P).card =
      p * ((normalizedSets p rows).filter P).card := by
  have hp := NeZero.pos p
  have h3 : Function.Injective (fun b : ZMod p => b+b+b) :=
    Finite.injective_iff_surjective.mpr third
  have him : ∀ b : ZMod p, ∀ C ∈ normalizedSets p rows,
      shift b C ∈ extremizers p n := by
    intro b C hc
    obtain ⟨hn,hz⟩ := (mem_normal tree sound C).mp hc
    have hn' := (shift_card b C).trans hn
    refine (mem_extremizers _).mpr ⟨hn',sharp _ hn' ?_⟩
    have h := card_lt_card (ssubset_univ_iff.mpr
      (show sums 3 (shift b C) ≠ univ from
        fun e => shift_hole b hz (e.symm ▸ mem_univ _)))
    rwa [card_univ, ZMod.card] at h
  symm
  rw [show p * ((normalizedSets p rows).filter P).card =
      ((univ : Finset (ZMod p)) ×ˢ ((normalizedSets p rows).filter P)).card by
        rw [card_product, card_univ, ZMod.card]]
  apply card_bij (fun r _ => shift r.1 r.2)
  · rintro ⟨b,C⟩ h
    obtain ⟨hc,hpc⟩ := mem_filter.mp (mem_product.mp h).2
    exact mem_filter.mpr ⟨him b C hc,hP b C hpc⟩
  · rintro ⟨b,C⟩ hc ⟨d,D⟩ hd he
    change shift b C = shift d D at he
    have hc' := (mem_filter.mp (mem_product.mp hc).2).1
    have hd' := (mem_filter.mp (mem_product.mp hd).2).1
    have hu := shift_hole b ((mem_normal tree sound C).mp hc').2
    have hv := shift_hole d ((mem_normal tree sound D).mp hd').2
    rw [← he] at hv
    have hbd := h3 (unique_hole ((mem_extremizers _).mp (him b C hc')).2 hu hv)
    subst d
    have hcd := congrArg (shift (-b)) he
    rw [shift_back,shift_back] at hcd
    rw [hcd]
  · intro A hA
    obtain ⟨hA',hpa⟩ := mem_filter.mp hA
    obtain ⟨hn,hs⟩ := (mem_extremizers _).mp hA'
    obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
      (show (sums 3 A).card < (univ : Finset (ZMod p)).card by
        rw [card_univ,ZMod.card,hs]; omega)
    obtain ⟨b,rfl⟩ := third v
    have hz : 0 ∉ sums 3 (shift (-b) A) := by
      simpa [shift, sub_eq_add_neg] using shift_missing A b hv
    refine ⟨(b,shift (-b) A),mem_product.mpr ⟨mem_univ _,mem_filter.mpr
      ⟨(mem_normal tree sound _).mpr ⟨(shift_card _ _).trans hn,hz⟩,hP _ _ hpa⟩⟩,?_⟩
    simpa only [neg_neg] using shift_back (-b) A

private theorem complementary {T : Type*} (F : Finset T) (P : T → Prop) [DecidablePred P]
    {u v : ℕ} (ht : F.card = u) (hf : (F.filter P).card = v) :
    (F.filter (fun x => ¬P x)).card = u-v := by
  have hs := card_filter_add_card_filter_not (s := F) P
  rw [ht, hf] at hs
  omega

theorem lower11 (X : Finset (ZMod 11)) (h : X.card = 6) :
    10 ≤ (sums 3 X).card := by
  by_cases hs : (sums 3 X).card < 11
  · exact ((classify11 _ h).mpr
      (classify_of_normalized third11 normalized11 h hs)).ge
  · omega

theorem counts11 :
    (extremizers 11 6).card = 77 ∧
    ((extremizers 11 6).filter (fun A => inOrbit A (range 6))).card = 55 ∧
    ((extremizers 11 6).filter (fun A => ¬inOrbit A (range 6))).card = 22 := by
  have sharp : ∀ X : Finset (ZMod 11), X.card = 6 →
      (sums 3 X).card < 11 → (sums 3 X).card = 11-1 := by
    intro X h hs
    have := lower11 X h
    omega
  have total := count_shifts search11 good11 sharp third11 (fun _ => True)
    (fun _ _ _ => trivial)
  simp only [filter_true, size11.1] at total
  have progressions := count_shifts search11 good11 sharp third11
    (fun A => inOrbit A (range 6)) (fun b C h => shift_shape b C _ h)
  rw [size11.2] at progressions
  exact ⟨total,progressions,complementary (extremizers 11 6)
    (fun A => inOrbit A (range 6)) total progressions⟩

theorem lower17 (X : Finset (ZMod 17)) (h : X.card = 8) :
    16 ≤ (sums 3 X).card := by
  by_cases hs : (sums 3 X).card < 17
  · exact ((classify17 _ h).mpr
      (classify_of_normalized third17 normalized17 h hs)).ge
  · omega

theorem counts17 :
    (extremizers 17 8).card = 170 ∧
    ((extremizers 17 8).filter (fun A => inOrbit A (range 8))).card = 136 ∧
    ((extremizers 17 8).filter (fun A => ¬inOrbit A (range 8))).card = 34 := by
  have sharp : ∀ X : Finset (ZMod 17), X.card = 8 →
      (sums 3 X).card < 17 → (sums 3 X).card = 17-1 := by
    intro X h hs
    have := lower17 X h
    omega
  have total := count_shifts search17 good17 sharp third17 (fun _ => True)
    (fun _ _ _ => trivial)
  simp only [filter_true, size17.1] at total
  have progressions := count_shifts search17 good17 sharp third17
    (fun A => inOrbit A (range 8)) (fun b C h => shift_shape b C _ h)
  rw [size17.2] at progressions
  exact ⟨total,progressions,complementary (extremizers 17 8)
    (fun A => inOrbit A (range 8)) total progressions⟩

end Restricted.Orbits
