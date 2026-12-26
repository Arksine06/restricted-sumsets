module

public import Restricted.Shapes

@[expose] public section
/-!
# Uniqueness of progression parameters up to reversal

If a set of n consecutive multiples also has positive step u in the
original indices, then u ≥ 2 would take both n−u and n−u+1 outside the set.
Only the last point may leave. This works without choosing an order on
the ambient group.
-/

namespace Restricted.Count
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ} {a b d e x : G}

theorem point {i : ℕ} (hi : i < n) : a + i • d ∈ positions (range n) a d :=
  mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩

theorem first_point (h : 0 < n) : a ∈ positions (range n) a d := by
  simpa using (point (a := a) (d := d) h)

theorem next_point (h : 1 < n) : a+d ∈ positions (range n) a d := by
  simpa using (point (a := a) (d := d) h)

theorem reverse_positions (n : ℕ) (a d : G) :
    positions (range n) (a+(n-1) • d) (-d) = positions (range n) a d := by
  ext x
  have eq (i : ℕ) (hi : i < n) :
      a+(n-1) • d+i • (-d) = a+(n-1-i) • d := by
    rw [smul_neg,← sub_eq_add_neg,sub_eq_iff_eq_add,add_assoc,← add_smul,
      Nat.sub_add_cancel (by omega)]
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hh := mem_range.mp hi
    rw [eq i hh]
    exact point (by omega)
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have hh := mem_range.mp hi
    refine mem_image.mpr ⟨n-1-i,mem_range.mpr (by omega),?_⟩
    rw [eq _ (by omega), Nat.sub_sub_self (by omega)]

theorem only_exit (hx : x ∈ positions (range n) a d)
    (h : x+d ∉ positions (range n) a d) : x = a+(n-1) • d := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  by_cases he : i+1 < n
  · apply False.elim
    apply h
    simpa only [succ_nsmul, add_assoc] using (point (a := a) (d := d) he)
  have := mem_range.mp hi
  rw [show i = n-1 by omega]

theorem outside (ho : n+2 ≤ addOrderOf d) {m : ℕ} (hm : n ≤ m) (hu : m ≤ n+1) :
    a+m • d ∉ positions (range n) a d := by
  intro h
  obtain ⟨i,hi,he⟩ := mem_image.mp h
  have hni := mem_range.mp hi
  have heq : i = m := nsmul_injOn_Iio_addOrderOf (x := d)
    (show i < addOrderOf d by omega) (show m < addOrderOf d by omega) (add_left_cancel he)
  omega

theorem positive_step (hn : 2 ≤ n) (ho : n+2 ≤ addOrderOf d)
    (he : positions (range n) b e = positions (range n) a d)
    {u : ℕ} (hu : 0 < u) (hun : u < n) (hstep : e = u • d) : b = a ∧ e = d := by
  have hedge (i : ℕ) (hi : i < n) (hlo : n ≤ i+u) (hhi : i+u ≤ n+1) :
      a+i • d = b+(n-1) • e := by
    apply only_exit
    · rw [he]
      exact point hi
    · rw [he, hstep, add_assoc, ← add_smul]
      exact outside ho hlo hhi
  have h1 : u = 1 := by
    by_contra hne
    have hleft := hedge (n-u) (by omega) (by omega) (by omega)
    have hright := hedge (n-u+1) (by omega) (by omega) (by omega)
    have hh : n-u = n-u+1 := nsmul_injOn_Iio_addOrderOf (x := d)
      (show n-u < addOrderOf d by omega) (show n-u+1 < addOrderOf d by omega)
      (add_left_cancel (hleft.trans hright.symm))
    omega
  have hde : e = d := by rw [hstep,h1,one_smul]
  have hlast := hedge (n-1) (by omega) (by omega) (by omega)
  rw [hde] at hlast
  exact ⟨(add_right_cancel hlast).symm,hde⟩

theorem parameters (hn : 2 ≤ n) (ho : n+2 ≤ addOrderOf d) (hne : e ≠ 0)
    (he : positions (range n) b e = positions (range n) a d) :
    (b = a ∧ e = d) ∨ (b = a+(n-1) • d ∧ e = -d) := by
  have hb : b ∈ positions (range n) a d := he ▸ first_point (by omega)
  have hc : b+e ∈ positions (range n) a d := he ▸ next_point hn
  obtain ⟨i,hi,hi'⟩ := mem_image.mp hb
  obtain ⟨j,hj,hj'⟩ := mem_image.mp hc
  have hin := mem_range.mp hi
  have hjn := mem_range.mp hj
  rcases lt_trichotomy i j with h|h|h
  · left
    apply positive_step hn ho he (u := j-i) (by omega) (by omega)
    apply add_left_cancel (a := b)
    rw [← hj', ← hi',add_assoc,← add_smul,Nat.add_sub_of_le h.le]
  · subst j
    rw [hi'] at hj'
    exact (hne (add_left_cancel (hj'.symm.trans (add_zero _).symm))).elim
  · right
    have hstep : -e = (i-j) • d := by
      apply add_left_cancel (a := b+e)
      conv_rhs => rw [← hj',add_assoc,← add_smul,Nat.add_sub_of_le h.le,hi']
      simp
    obtain ⟨hb',he'⟩ := positive_step hn ho ((reverse_positions n b e).trans he)
      (by omega : 0 < i-j) (by omega) hstep
    rw [← hb',← he',smul_neg]
    constructor
    · abel
    · simp

end Restricted.Count
