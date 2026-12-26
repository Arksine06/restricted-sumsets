module

public import Restricted.Basic
public import Restricted.OrbitsSearch

@[expose] public section
/-!
The finite search in OrbitsSearch is complete for every modulus.
The domain of residues is a Finset, not a list with multiplicities.
-/
namespace Restricted.Orbits

open Finset

theorem mem_triples {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {v : G} :
    v ∈ sums 3 A ↔ ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x + y + z = v := by
  constructor
  · intro hv
    obtain ⟨B,hB,h⟩ := mem_image.mp hv
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
    obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hc
    exact ⟨x, hs (by simp), y, hs (by simp), z, hs (by simp), hxy, hxz, hyz,
      by simpa [sum_insert, hxy, hxz, hyz, add_assoc] using h⟩
  · rintro ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,he⟩
    refine mem_image.mpr ⟨{x,y,z}, mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · simp [insert_subset_iff, hx, hy, hz]
    · exact card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩
    · simpa [sum_insert, hxy, hxz, hyz, add_assoc] using he

def points (p : ℕ) (l : List ℕ) : Finset (ZMod p) :=
  l.toFinset.image fun i : ℕ => (i : ZMod p)

theorem mem_points {p : ℕ} {l : List ℕ} {a : ZMod p} :
    a ∈ points p l ↔ ∃ i ∈ l, (i : ZMod p) = a := by
  simp only [points, mem_image, List.mem_toFinset]

variable {p : ℕ} [NeZero p] {A : Finset (ZMod p)}

private theorem keep_necessary (h0 : 0 ∉ sums 3 A) (x y : ℕ)
    (hx : (x : ZMod p) ∈ A) (hy : (y : ZMod p) ∈ A)
    {acc : List ℕ} (ha : points p acc ⊆ A) : keep p x acc y = true := by
  apply List.all_eq_true.mpr
  intro z hz
  have hz' := ha (mem_points.mpr ⟨z, hz, rfl⟩)
  simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  by_cases hxy : (x : ZMod p) = (y : ZMod p)
  · exact Or.inl (Or.inl (Or.inr (by simpa only [ZMod.val_natCast] using congrArg ZMod.val hxy)))
  by_cases hxz : (x : ZMod p) = (z : ZMod p)
  · exact Or.inl (Or.inr (by simpa only [ZMod.val_natCast] using congrArg ZMod.val hxz))
  by_cases hyz : (y : ZMod p) = (z : ZMod p)
  · exact Or.inr (by simpa only [ZMod.val_natCast] using congrArg ZMod.val hyz)
  refine Or.inl (Or.inl (Or.inl ?_))
  intro e
  apply h0
  refine mem_triples.mpr ⟨_,hx,_,hy,_,hz',hxy,hxz,hyz,?_⟩
  rw [← Nat.cast_add, ← Nat.cast_add]
  exact ZMod.val_injective p (by simpa only [ZMod.val_natCast, ZMod.val_zero] using e)

/-- Follow a fixed admissible target down the search tree.
Q is the subset of the target that still has to be selected. -/
theorem search_complete (h0 : 0 ∉ sums 3 A)
    (fuel : ℕ) (acc pool : List ℕ) (Q : Finset (ZMod p))
    (hall : points p acc ∪ Q = A)
    (hsub : Q ⊆ points p pool)
    (hbound : pool.length ≤ fuel) :
    ∃ l ∈ search p fuel Q.card acc pool, points p l = A := by
  have stop (t : ℕ) (a xs : List ℕ) (q : Finset (ZMod p))
      (he : points p a ∪ q = A) (h : q.card = 0) :
      ∃ l ∈ search p t q.card a xs, points p l = A := by
    refine ⟨a.reverse, ?_, ?_⟩
    · rw [h]; cases t <;> cases xs <;> simp [search]
    · simpa [points, card_eq_zero.mp h] using he
  induction fuel generalizing acc pool Q with
  | zero =>
    have hc : Q.card ≤ pool.length :=
      (card_le_card hsub).trans (card_image_le.trans pool.toFinset_card_le)
    exact stop _ _ _ _ hall (by omega)
  | succ t ih =>
      have hc : Q.card ≤ pool.length :=
        (card_le_card hsub).trans (card_image_le.trans pool.toFinset_card_le)
      by_cases h : Q.card = 0
      · exact stop _ _ _ _ hall h
      cases pool with
      | nil => simp only [List.length_nil] at hc; omega
      | cons x xs =>
        rw [search, ite_eq_right h, ite_eq_right (Nat.not_lt.mpr hc)]
        simp only [List.length_cons, Nat.succ_le_succ_iff] at hbound
        by_cases hx : (x : ZMod p) ∈ Q
        · have ha : points p acc ⊆ A := by rw [←hall]; exact subset_union_left
          have hr : Q ⊆ A := by rw [←hall]; exact subset_union_right
          have hall' : points p (x::acc) ∪ Q.erase x = A := by
            rw [show points p (x :: acc) = insert (x : ZMod p) (points p acc) by
                 simp only [points, List.toFinset_cons, image_insert],
                insert_union_comm, insert_erase hx, hall]
          have hsub' : Q.erase x ⊆ points p (xs.filter (keep p x acc)) := by
            intro y hy
            obtain ⟨hne, hmem⟩ := mem_erase.mp hy
            obtain ⟨z,hz,rfl⟩ := mem_points.mp (hsub hmem)
            rcases List.mem_cons.mp hz with hzx | hzs
            · exact (hne (by rw [hzx])).elim
            · exact mem_points.mpr ⟨_, List.mem_filter.mpr
                ⟨hzs, keep_necessary h0 x z (hr hx) (hr hmem) ha⟩, rfl⟩
          obtain ⟨l,hl,he⟩ := ih _ _ _ hall' hsub'
            ((List.length_filter_le _ _).trans hbound)
          rw [card_erase_of_mem hx] at hl
          exact ⟨l,List.mem_append.mpr (.inl hl),he⟩
        · have hsub' : Q ⊆ points p xs := by
            intro y hy
            obtain ⟨z,hz,rfl⟩ := mem_points.mp (hsub hy)
            rcases List.mem_cons.mp hz with hzx | hzs
            · exact (hx (hzx ▸ hy)).elim
            · exact mem_points.mpr ⟨_, hzs, rfl⟩
          obtain ⟨l,hl,he⟩ := ih acc xs Q hall hsub' hbound
          exact ⟨l,List.mem_append.mpr (.inr hl),he⟩

theorem zero_complete {n : ℕ} (hA : A.card = n) (h0 : 0 ∉ sums 3 A) :
    ∃ l ∈ zeroLists p n, points p l = A := by
  subst n
  refine search_complete h0 p [] (List.range p) A (by simp [points]) ?_ (by simp)
  intro x _
  exact mem_points.mpr ⟨x.val,List.mem_range.mpr x.val_lt,x.natCast_zmod_val⟩

end Restricted.Orbits
