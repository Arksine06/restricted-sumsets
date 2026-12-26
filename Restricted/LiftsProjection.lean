module

public import Restricted.Basic
public import Restricted.Lifts

@[expose] public section
/-!
# Equality transport through a projection

We start only with injectivity on the *restricted* sumset. Padding either
of two smaller subsets by the same disjoint set reflects equality in the
quotient back to the original group. The main results below use this to
recover the whole extremizer from the shape of its projection.
-/

namespace Restricted

open Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] [DecidableEq G]
    {A : Finset G} {k : ℕ} {φ : G →+ H}

/-- Padding works even if the two original subsets meet. -/
theorem reflect_subsum (hφ : Set.InjOn φ (sums k A)) {S T : Finset G}
    (hS : S ⊆ A) (hT : T ⊆ A) (hc : S.card = T.card)
    (hk : S.card ≤ k) (hA : k + S.card ≤ A.card)
    (heq : φ (∑ a ∈ S, a) = φ (∑ a ∈ T, a)) :
    (∑ a ∈ S, a) = ∑ a ∈ T, a := by
  have cap : k - S.card ≤ (A \ (S ∪ T)).card := by
    have hu := card_union_le S T
    have hv : A.card ≤ (A \ (S ∪ T)).card + (S ∪ T).card :=
      card_le_card_sdiff_add_card
    omega
  obtain ⟨P, hP, hp⟩ := exists_subset_card_eq cap
  have aux : ∀ U : Finset G, U ⊆ A → U ⊆ S ∪ T → U.card = S.card →
      (∑ a ∈ U, a) + (∑ a ∈ P, a) ∈ sums k A := by
    intro U hU hu hc'
    have hdis : Disjoint U P := Finset.disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp (hP hy)).2 (hu hx)
    refine mem_image.mpr ⟨U ∪ P, mem_powersetCard.mpr ⟨?_, ?_⟩, sum_union hdis⟩
    · exact union_subset hU (fun _ ht => (mem_sdiff.mp (hP ht)).1)
    · rw [card_union_of_disjoint hdis]
      omega
  apply add_right_cancel (b := ∑ a ∈ P, a)
  apply hφ (aux S hS subset_union_left rfl) (aux T hT subset_union_right hc.symm)
  rw [map_add, map_add, heq]

/-- No separate injectivity assumption on the original set is necessary. -/
theorem reflect_points (hφ : Set.InjOn φ (sums k A)) (hk : 1 ≤ k)
    (hA : k + 1 ≤ A.card) : Set.InjOn φ A := by
  intro x hx y hy heq
  have h := reflect_subsum (S := {x}) (T := {y}) hφ
    (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    (by simp) (by simpa using hk) (by simpa using hA) (by simpa using heq)
  simpa using h

/-- Equal restricted pair sums in the projection lift to equal sums. -/
theorem reflect_pairs (hφ : Set.InjOn φ (sums k A)) (hk : 2 ≤ k)
    (hA : k + 2 ≤ A.card) {x y z w : G}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) (hw : w ∈ A)
    (hxy : x ≠ y) (hzw : z ≠ w)
    (heq : φ x + φ y = φ z + φ w) : x + y = z + w := by
  have h := reflect_subsum (S := {x, y}) (T := {z, w}) hφ
    (insert_subset hx (singleton_subset_iff.mpr hy))
    (insert_subset hz (singleton_subset_iff.mpr hw)) (by simp [hxy, hzw])
    (by simpa [hxy] using hk) (by simpa [hxy] using hA)
    (by simpa [hxy, hzw] using heq)
  simpa [hxy, hzw] using h

variable [DecidableEq H]

/-- The image of a set of natural-number labels under an affine map. -/
def positions (I : Finset ℕ) (a d : G) : Finset G :=
  I.image fun i => a + i • d

/-- Pull back a labelling through an injective projection, preserving all
equalities between sums of distinct pairs of labels. -/
theorem label_projection (hφ : Set.InjOn φ (sums k A))
    (hk : 2 ≤ k) (hA : k + 2 ≤ A.card)
    {I : Finset ℕ} (hc : A.card = I.card) {a d : H}
    (hp : A.image φ = positions I a d) :
    ∃ x : ℕ → G, A = I.image x ∧ Set.InjOn x I ∧
      (∀ i ∈ I, φ (x i) = a + i • d) ∧
      (∀ i ∈ I, ∀ j ∈ I, ∀ u ∈ I, ∀ v ∈ I, i ≠ j → u ≠ v →
        (i + j) • d = (u + v) • d → x i + x j = x u + x v) := by
  have hinj := reflect_points hφ (by omega) (by omega)
  have ex : ∀ i : ℕ, ∃ b : G, i ∈ I → b ∈ A ∧ φ b = a + i • d := by
    intro i
    by_cases hi : i ∈ I
    · have he : a + i • d ∈ A.image φ := by
        rw [hp]
        exact mem_image_of_mem _ hi
      obtain ⟨b, hb, hval⟩ := mem_image.mp he
      exact ⟨b, fun _ => ⟨hb, hval⟩⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose x hx using ex
  have hAx : A = I.image x := by
    ext b
    constructor
    · intro hb
      have hb' := mem_image_of_mem φ hb
      rw [hp] at hb'
      obtain ⟨i, hi, he⟩ := mem_image.mp hb'
      exact mem_image.mpr ⟨i, hi, hinj (hx i hi).1 hb ((hx i hi).2.trans he)⟩
    · intro hb
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
      exact (hx i hi).1
  have hxinj : Set.InjOn x I := card_image_iff.mp (hAx ▸ hc : (I.image x).card = I.card)
  refine ⟨x, hAx, hxinj, fun i hi => (hx i hi).2, ?_⟩
  intro i hi j hj u hu v hv hij huv heq
  apply reflect_pairs hφ hk hA (hx i hi).1 (hx j hj).1 (hx u hu).1 (hx v hv).1
    (fun h => hij (hxinj hi hj h)) (fun h => huv (hxinj hu hv h))
  rw [(hx i hi).2, (hx j hj).2, (hx u hu).2, (hx v hv).2,
    add_add_add_comm a _ a _, add_add_add_comm a (u • d) a _, ← add_smul, ← add_smul, heq]

omit [DecidableEq G] in
/-- The differences with initial indices separated by at least two agree.
For the comparison of the first two differences use index 3 as a bridge. -/
theorem rigid_progression {n : ℕ} (hn : 5 ≤ n) (x : ℕ → G)
    (h : ∀ i j : ℕ, i + 1 < j → j + 1 < n →
      x (i+1) + x j = x i + x (j+1)) :
    ∀ i < n, x i = x 0 + i • (x 1 - x 0) := by
  have step : ∀ i : ℕ, i + 1 < n → x (i+1) = x i + (x 1 - x 0) := by
    intro i hi
    by_cases he : i = 0
    · subst i
      abel
    by_cases he' : i = 1
    · subst i
      have h₀ := h 0 3 (by decide) (by omega)
      have h₁ := h 1 3 (by decide) (by omega)
      linear_combination (norm := abel) h₁ - h₀
    · have h₀ := h 0 i (by omega) hi
      linear_combination (norm := abel) -h₀
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [step i hi, ih (by omega), add_smul, one_smul, add_assoc]

/-- Every affine interval of distinct projected labels lifts to an affine
interval. The conclusion retains exactly the original length. -/
theorem lift_progression (hφ : Set.InjOn φ (sums k A))
    (hk : 2 ≤ k) (hA : k + 2 ≤ A.card)
    {n : ℕ} (hn : 5 ≤ n) (hc : A.card = n) {a d : H}
    (hp : A.image φ = positions (range n) a d) :
    ∃ b e : G, A = positions (range n) b e ∧ e ≠ 0 ∧ φ b = a ∧ φ e = d := by
  obtain ⟨x, hx, hxinj, proj, rel⟩ := label_projection hφ hk hA
    (by simpa using hc) hp
  have h0 : 0 ∈ range n := mem_range.mpr (by omega)
  have h1 : 1 ∈ range n := mem_range.mpr (by omega)
  have hs : ∀ i < n, x i = x 0 + i • (x 1 - x 0) := by
    apply rigid_progression hn
    intro i j hij hj
    apply rel (i+1) (mem_range.mpr (by omega)) j (mem_range.mpr (by omega))
      i (mem_range.mpr (by omega)) (j+1) (mem_range.mpr hj) (by omega) (by omega)
    rw [show i + 1 + j = i + (j + 1) by omega]
  refine ⟨x 0, x 1 - x 0, ?_, ?_, ?_, ?_⟩
  · exact hx.trans (image_congr (fun i hi => hs i (mem_range.mp hi)))
  · exact sub_ne_zero.mpr (fun h => absurd (hxinj h1 h0 h) (by decide))
  · simpa using proj 0 h0
  · rw [map_sub, proj 1 h1, proj 0 h0, one_smul, zero_smul]
    abel

/-- The order-11 exception cannot gain any further degrees of freedom
under lifting. The generator has exact order 11 in the original group. -/
theorem lift11 (hφ : Set.InjOn φ (sums k A))
    (hk : 2 ≤ k) (hA : k + 2 ≤ A.card)
    (hc : A.card = 6) {a d : H}
    (hd : 11 • d = 0)
    (hp : A.image φ = positions {0, 1, 2, 4, 5, 7} a d) :
    ∃ b e : G, A = positions {0, 1, 2, 4, 5, 7} b e ∧
      addOrderOf e = 11 ∧ φ b = a ∧ φ e = d := by
  obtain ⟨x, hx, hxinj, proj, rel⟩ := label_projection hφ hk hA
    (hc.trans (by decide)) hp
  have hne : x 1 ≠ x 0 := fun h =>
    absurd (hxinj (by decide : 1 ∈ ({0, 1, 2, 4, 5, 7} : Finset ℕ))
      (by decide : 0 ∈ ({0, 1, 2, 4, 5, 7} : Finset ℕ)) h) (by decide)
  obtain ⟨ho, h2, h4, h5, h7⟩ := rigid11 x hne
    (rel 0 (by decide) 1 (by decide) 5 (by decide) 7 (by decide) (by decide) (by decide) (by
      change (1 : ℕ) • d = (12 : ℕ) • d
      rw [show 12 = 1 + 11 by decide, add_smul, hd, add_zero]))
    (rel 0 (by decide) 5 (by decide) 1 (by decide) 4 (by decide) (by decide) (by decide) rfl)
    (rel 0 (by decide) 7 (by decide) 2 (by decide) 5 (by decide) (by decide) (by decide) rfl)
    (rel 1 (by decide) 5 (by decide) 2 (by decide) 4 (by decide) (by decide) (by decide) rfl)
    (rel 2 (by decide) 7 (by decide) 4 (by decide) 5 (by decide) (by decide) (by decide) rfl)
  refine ⟨x 0, x 1 - x 0, ?_, ho, ?_, ?_⟩
  · refine hx.trans (image_congr ?_)
    intro i hi
    change i ∈ ({0, 1, 2, 4, 5, 7} : Finset ℕ) at hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp only [one_smul]
      abel
    · exact h2
    · exact h4
    · exact h5
    · exact h7
  · simpa using proj 0 (by decide)
  · rw [map_sub, proj 1 (by decide), proj 0 (by decide), one_smul, zero_smul]
    abel

/-- The order-17 exception cannot gain any further degrees of freedom
under lifting. The generator has exact order 17 in the original group. -/
theorem lift17 (hφ : Set.InjOn φ (sums k A))
    (hk : 2 ≤ k) (hA : k + 2 ≤ A.card)
    (hc : A.card = 8) {a d : H}
    (hd : 17 • d = 0)
    (hp : A.image φ = positions {0, 1, 2, 4, 10, 12, 13, 14} a d) :
    ∃ b e : G, A = positions {0, 1, 2, 4, 10, 12, 13, 14} b e ∧
      addOrderOf e = 17 ∧ φ b = a ∧ φ e = d := by
  obtain ⟨x, hx, hxinj, proj, rel⟩ := label_projection hφ hk hA
    (hc.trans (by decide)) hp
  have hne : x 1 ≠ x 0 := fun h =>
    absurd (hxinj (by decide : 1 ∈ ({0, 1, 2, 4, 10, 12, 13, 14} : Finset ℕ))
      (by decide : 0 ∈ ({0, 1, 2, 4, 10, 12, 13, 14} : Finset ℕ)) h) (by decide)
  obtain ⟨ho, h2, h4, h10, h12, h13, h14⟩ := rigid17 x hne
    (rel 0 (by decide) 1 (by decide) 4 (by decide) 14 (by decide) (by decide) (by decide) (by
      change (1 : ℕ) • d = (18 : ℕ) • d
      rw [show 18 = 1 + 17 by decide, add_smul, hd, add_zero]))
    (rel 0 (by decide) 10 (by decide) 13 (by decide) 14 (by decide) (by decide) (by decide) (by
      change (10 : ℕ) • d = (27 : ℕ) • d
      rw [show 27 = 10 + 17 by decide, add_smul, hd, add_zero]))
    (rel 0 (by decide) 12 (by decide) 2 (by decide) 10 (by decide) (by decide) (by decide) rfl)
    (rel 0 (by decide) 13 (by decide) 1 (by decide) 12 (by decide) (by decide) (by decide) rfl)
    (rel 0 (by decide) 14 (by decide) 1 (by decide) 13 (by decide) (by decide) (by decide) rfl)
    (rel 0 (by decide) 14 (by decide) 2 (by decide) 12 (by decide) (by decide) (by decide) rfl)
    (rel 1 (by decide) 4 (by decide) 10 (by decide) 12 (by decide) (by decide) (by decide) (by
      change (5 : ℕ) • d = (22 : ℕ) • d
      rw [show 22 = 5 + 17 by decide, add_smul, hd, add_zero]))
  refine ⟨x 0, x 1 - x 0, ?_, ho, ?_, ?_⟩
  · refine hx.trans (image_congr ?_)
    intro i hi
    change i ∈ ({0, 1, 2, 4, 10, 12, 13, 14} : Finset ℕ) at hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp only [one_smul]
      abel
    · exact h2
    · exact h4
    · exact h10
    · exact h12
    · exact h13
    · exact h14
  · simpa using proj 0 (by decide)
  · rw [map_sub, proj 1 (by decide), proj 0 (by decide), one_smul, zero_smul]
    abel

end Restricted
