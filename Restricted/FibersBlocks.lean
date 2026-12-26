module

public import Restricted.FibersBase
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section
/-!
# Degree interval of a Jordan occupation component

The same integer interval lemma used for progression sums applies inside
each Jordan block. The index increase in one slot preserves all occupation
numbers and increases the total degree by exactly one.
-/

open Finset
namespace Restricted.Projection.Blocks

variable {q n k : ℕ} {x : Fin n → ZMod q}

abbrev Block (x : Fin n → ZMod q) := Σ a : ZMod q, Fin (caps x a)

def label (v : Fin k → Block x) (i : Fin k) : ZMod q := (v i).1

def positions (v : Fin k → Block x) (a : ZMod q) : Finset (Fin k) :=
  univ.filter fun i => label v i = a

def occ (v : Fin k → Block x) (a : ZMod q) : ℕ := (positions v a).card

def level (v : Fin k → Block x) (i : Fin k) : ℕ := (v i).2.val

def degree (v : Fin k → Block x) := ∑ i, level v i

def residue (v : Fin k → Block x) := ∑ i, label v i

variable {v : Fin k → Block x}

theorem level_inj (hi : Function.Injective v) (a : ZMod q) :
    Set.InjOn (level v) (positions v a) := by
  intro i h j h' he
  have hh : (v i).1 = (v j).1 := (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm
  exact hi (Sigma.ext hh ((Fin.heq_ext_iff (congrArg (caps x) hh)).mpr he))

theorem levels_subset (v : Fin k → Block x) (a : ZMod q) :
    (positions v a).image (level v) ⊆ range (caps x a) := by
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  rw [mem_range, ← (mem_filter.mp hi).2]
  exact (v i).2.isLt

theorem occ_le (hi : Function.Injective v) (a : ZMod q) :
    occ v a ≤ caps x a := by
  have h := card_le_card (levels_subset v a)
  rw [card_image_of_injOn (level_inj hi a), card_range] at h
  exact h

theorem degree_interval (hi : Function.Injective v) (a : ZMod q) :
    tri (occ v a) ≤ ∑ i ∈ positions v a, level v i ∧
    ∑ i ∈ positions v a, level v i ≤ tri (occ v a) + occ v a * (caps x a - occ v a) := by
  apply (idx_bounds _ _ _).mp
  rw [Nat.add_sub_of_le (occ_le hi a)]
  refine mem_image.mpr ⟨(positions v a).image (level v), mem_powersetCard.mpr
    ⟨levels_subset v a, card_image_of_injOn (level_inj hi a)⟩, ?_⟩
  rw [sum_image (level_inj hi a)]

/-- Raise a local index by one when the next position belongs to its block. -/
def raiseAt (v : Fin k → Block x) (i : Fin k) (h : level v i + 1 < caps x (label v i)) :
    Fin k → Block x := Function.update v i ⟨label v i, ⟨level v i + 1,h⟩⟩

variable {i : Fin k} (h : level v i + 1 < caps x (label v i))

@[simp] theorem label_raise : label (raiseAt v i h) = label v := by
  funext j
  by_cases hji : j = i
  · subst j; simp [label,raiseAt]
  · simp [label,raiseAt,hji]

@[simp] theorem occ_raise : occ (raiseAt v i h) = occ v := by
  funext a
  simp [occ, positions]

@[simp] theorem residue_raise : residue (raiseAt v i h) = residue v := by
  simp [residue]

@[simp] theorem degree_raise : degree (raiseAt v i h) = degree v + 1 := by
  have he : level (raiseAt v i h) = Function.update (level v) i (level v i + 1) := by
    funext j
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      unfold level raiseAt
      rw [Function.update_self]
      rfl
    · rw [Function.update_of_ne hji]
      unfold level raiseAt
      rw [Function.update_of_ne hji]
  have hs := sum_update_of_mem (mem_univ i) (level v) (level v i)
  rw [Function.update_eq_self] at hs
  unfold degree
  rw [he, sum_update_of_mem (mem_univ i), hs]
  omega

variable [Fact q.Prime]

def floorLevel (v : Fin k → Block x) := ∑ a, tri (occ v a)
def width (v : Fin k → Block x) := ∑ a, occ v a * (caps x a - occ v a)
def ceilingLevel (v : Fin k → Block x) := floorLevel v + width v

@[simp] theorem ceiling_raise : ceilingLevel (raiseAt v i h) = ceilingLevel v := by
  simp [ceilingLevel, floorLevel, width]

theorem occ_sum (v : Fin k → Block x) : ∑ a, occ v a = k := by
  unfold occ positions
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem occ_residue (v : Fin k → Block x) : ∑ a, occ v a • a = residue v := by
  rw [show residue v = ∑ i, id (label v i) from rfl, ← sum_fiberwise' univ (label v) id]
  simp [occ, positions]

theorem interval (hi : Function.Injective v) :
    floorLevel v ≤ degree v ∧ degree v ≤ ceilingLevel v := by
  unfold degree ceilingLevel floorLevel width
  rw [← sum_fiberwise univ (label v) (level v), ← sum_add_distrib]
  exact ⟨sum_le_sum (fun a _ => (degree_interval hi a).1),
    sum_le_sum (fun a _ => (degree_interval hi a).2)⟩

theorem ceiling_lt (hi : Function.Injective v) :
    ceilingLevel v < degree v + multiplicity x k (residue v) := by
  have hm : width v + 1 ≤ multiplicity x k (residue v) :=
    multiplicity_ge (occ_le hi) (occ_sum v) (occ_residue v)
  have hd := (interval hi).1
  unfold ceilingLevel
  omega

end Restricted.Projection.Blocks
