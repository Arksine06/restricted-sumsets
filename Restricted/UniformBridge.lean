module

public import Restricted.UniformSmall
public import Restricted.UniformLift

@[expose] public section
noncomputable section
namespace Restricted.Uniform
open Finset Equiv Certificates

variable {n k l s : ℕ} {K : Type*} [Field K]

def readTable (K : Type*) [Field K] (u : Certificates.Dual) : Coeff K u.a :=
  fun f => (table u f : K)

theorem raw_support {u : Certificates.Dual} {f : Fin u.a → ℕ}
    (hf : readTable K u f ≠ 0) : (∀ i, f i < u.a+u.b) ∧ StrictMono f := by
  unfold readTable table at hf
  split at hf
  next h => exact ⟨h.1,fun _ _ hi => h.2 _ _ hi⟩
  next => exact (hf (Int.cast_zero)).elim

theorem raw_on_monotone (K : Type*) [Field K] (u : Certificates.Dual)
    (f : Fin u.a → ℕ) (hm : Monotone f) :
    alternating (readTable K u) f = readTable K u f := by
  unfold alternating
  rw [sum_eq_single 1]
  · simp
  · intro σ _ hσ
    by_contra hn
    obtain ⟨_,hs⟩ := raw_support (mul_ne_zero_iff.mp hn).2
    have he : StrictMono σ := by
      intro i j hij
      exact lt_of_not_ge fun h => not_le.mpr (hs hij) (hm h)
    exact hσ (Equiv.ext (fun i => he.apply_eq))
  · simp

theorem inc_mono {f : Fin n → ℕ} (hm : StrictMono f) (i : Fin n) : Monotone (inc f i) := by
  intro j k hjk
  rcases hjk.eq_or_lt with rfl|h
  · exact le_rfl
  have he := hm h
  by_cases hj : j = i
  · subst i
    rw [inc_self,inc_of_ne _ h.ne']
    omega
  rw [inc_of_ne _ hj]
  by_cases hk : k = i
  · subst i
    rw [inc_self]
    omega
  rw [inc_of_ne _ hk]
  exact he.le

theorem table_ann (K : Type*) [Field K] (u : Certificates.Dual) (hu : u ∈ duals)
    (f : Fin u.a → ℕ) (hm : StrictMono f) (hb : ∀ i, f i < u.a+u.b) :
    ∑ i, alternating (readTable K u) (inc f i) = 0 := by
  have h := of_decide_eq_true (List.all_eq_true.mp verify_raises u hu)
  have hz := h (fun i => ⟨f i,hb i⟩) (fun _ _ h => hm h)
  change ∑ i, table u (inc f i) = 0 at hz
  simp_rw [fun i => raw_on_monotone K u _ (inc_mono hm i),readTable]
  rw [← Int.cast_sum,hz,Int.cast_zero]

theorem table_detect (K : Type*) [Field K] (u : Certificates.Dual) (hu : u ∈ duals) :
    ∑ i, alternating (readTable K u) (move u.s i) = (u.hook : K) := by
  have h := of_decide_eq_true (List.all_eq_true.mp verify_moves u hu)
  rw [← h]
  simp only [signedMove,alternating,readTable,Int.cast_sum,Int.cast_mul]

theorem table_support (K : Type*) [Field K] (u : Certificates.Dual)
    (h₂ : (2 : K) ≠ 0) (f : Fin u.a → ℕ) (hf : alternating (readTable K u) f ≠ 0) :
    Function.Injective f ∧ ∀ i, f i < u.a+u.b := by
  refine ⟨alt_injective hf h₂,?_⟩
  obtain ⟨σ,hσ⟩ := alt_support hf
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact (raw_support hσ).1 j

theorem small_full (K : Type*) [Field K] (u : Certificates.Dual) (hu : u ∈ duals)
    (q : ℕ) [CharP K q] (hq : u.a*u.b+1 < q) (h₂ : (2 : K) ≠ 0) :
    Nonempty (FullDual K u.a u.b u.s) := by
  have hv := List.all_eq_true.mp verify_duals u hu
  obtain ⟨hf,_⟩ := Bool.and_eq_true_iff.mp hv
  obtain ⟨_,_,_,hval,_,_⟩ := of_decide_eq_true hf
  refine ⟨⟨alternating (readTable K u),alt_swap _,table_support K u h₂,
    table_ann K u hu,?_⟩⟩
  change (∑ i, alternating (readTable K u) (move u.s i)) ≠ 0
  rw [table_detect K u hu,← hval]
  have hn := (dual_separates u hu hq).2
  exact fun he => hn (Int.natCast_dvd_natCast.mp
    (Int.dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff K q _).mp he)))

/-- All weights are covered by a functional on the full rectangle or by
one of the nine parameter rows requiring a two-column minor. -/
theorem full_dual_or_minor (K : Type*) [Field K] (k l s q : ℕ) [Fact q.Prime] [CharP K q]
    (hk : 3 ≤ k) (hl : k ≤ l) (hs : 2 ≤ s) (hn : s < k+l) (hq : k*l+1 < q) :
    Nonempty (FullDual K k l s) ∨ (∃ w ∈ minors, w.k = k ∧ w.l = l ∧ w.s = s) := by
  have hkl := Nat.mul_le_mul_right l hk
  have h₂ : (2 : K) ≠ 0 := by
    simpa using nat_nonzero K 2 q (by decide) (by omega)
  by_cases h : s ≤ 7
  · rcases covered k l s hk hl hs h hn with ⟨u,hu,ha,hb,he⟩ | hm
    · have huq := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul ha hb) 1) hq
      obtain ⟨D⟩ := small_full K u hu q huq h₂
      subst s
      exact Or.inl (D.enlarge q ha hb (by omega) (by omega) (by omega))
    · exact Or.inr hm
  · obtain ⟨a,ha,hak,has,hb,⟨D⟩⟩ := large_dual K k l s q hk hl (by omega) hn hq
    obtain ⟨D'⟩ := D.full (by omega) (by omega)
    exact Or.inl (D'.enlarge q hak hb (by omega) (by omega) (by omega))

end Restricted.Uniform
