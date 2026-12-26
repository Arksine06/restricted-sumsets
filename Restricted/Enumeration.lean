module

public import Restricted.GroupCount
public import Restricted.FourCount
public import Restricted.Complete

@[expose] public section
/-! Counts of equality sets in the full strict range. -/
namespace Restricted
open Finset
variable (G : Type*) [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- Count the sets themselves, distinguishing different translates. -/
noncomputable def number (k l : ℕ) : ℕ :=
  let N := Fintype.card G
  let p := (Nat.card G).minFac
  if k = 2 ∧ l = 2 then N * ((N-1)/2).choose 2
  else N*(N-1)/2 +
    if (p = 11 ∧ k = 3 ∧ l = 3) ∨ (p = 17 ∧ k = 3 ∧ l = 5)
    then 2*N*((primeTorsion G p).card-1)/(p-1)
    else 0

theorem equality_count (k l : ℕ) (hk : 2 ≤ k) (hl : k ≤ l)
    (ht : k*l+1 < (Nat.card G).minFac) :
    (extremalSets G k l).card = number G k l := by
  by_cases hl3 : 3 ≤ l
  · have hp : ¬ (k = 2 ∧ l = 2) := by omega
    unfold number
    simp only [ite_eq_right hp]
    exact group_count G k l hk hl hl3 ht (fixed_classification hk hl hl3 ht)
  have h : k = 2 := by omega
  have h' : l = 2 := by omega
  subst k l
  unfold number
  simp only [and_self,ite_true]
  exact Four.four_count G ht

theorem extremal_complement (h l : ℕ) : extremalSets G h l = extremalSets G l h := by
  ext X
  simp only [extremalSets,mem_filter,mem_powersetCard,subset_univ,true_and]
  rw [Nat.add_comm l h,Nat.mul_comm l h]
  apply and_congr_right
  intro hc
  have hc' := complement_card X h (by omega)
  rw [hc,Nat.add_sub_cancel_left] at hc'
  rw [hc']

theorem count_by_h (n h : ℕ) (hh : 2 ≤ h) (hm : h+2 ≤ n)
    (ht : h*(n-h)+1 < (Nat.card G).minFac) :
    (((univ : Finset G).powersetCard n).filter
      (fun X => (sums h X).card = h*(n-h)+1)).card =
        number G (min h (n-h)) (max h (n-h)) := by
  have hset : ((univ : Finset G).powersetCard n).filter
        (fun X => (sums h X).card = h*(n-h)+1) = extremalSets G h (n-h) := by
    rw [extremalSets,Nat.add_sub_of_le (by omega : h ≤ n)]
  rw [hset]
  by_cases hle : h ≤ n-h
  · rw [min_eq_left hle,max_eq_right hle]
    exact equality_count G _ _ hh hle ht
  have hge : n-h ≤ h := by omega
  rw [min_eq_right hge,max_eq_left hge,extremal_complement]
  exact equality_count G _ _ (by omega) hge (by rwa [Nat.mul_comm])

end Restricted
