module

public import Restricted.UniformPair

@[expose] public section
noncomputable section
namespace Restricted.Uniform
open Finset Equiv

variable {n : ℕ} {K : Type*} [Field K]

/-- Permutations classified by their first two images, in successive
decompositions. -/
def pick (i : Fin (n+2)) (j : Fin (n+1)) (τ : Perm (Fin n)) : Perm (Fin (n+2)) :=
  Perm.decomposeFin.symm (i,Perm.decomposeFin.symm (j,τ))

theorem pick_zero (i : Fin (n+2)) (j : Fin (n+1)) (τ : Perm (Fin n)) :
    pick i j τ 0 = i := by
  simp only [pick, Perm.decomposeFin_symm_apply_zero]

theorem pick_one (i : Fin (n+2)) (j : Fin (n+1)) (τ : Perm (Fin n)) :
    pick i j τ 1 = Equiv.swap 0 i j.succ := by
  simp only [pick,Perm.decomposeFin_symm_apply_one,Perm.decomposeFin_symm_apply_zero]

theorem pick_tail (f : Fin (n+2) → ℕ) (i : Fin (n+2)) (τ : Perm (Fin n))
    (hi : i = 0 ∨ i = 1) : tail₂ (f ∘ pick i 0 τ) = tail₂ f ∘ τ := by
  funext j
  simp only [tail₂,Function.comp_apply,pick,Perm.decomposeFin_symm_apply_succ,swap_self,
    Equiv.refl_apply]
  have he : (τ j).succ.succ ≠ i := by
    rcases hi with rfl|rfl
    · exact Fin.succ_ne_zero _
    · exact succ₂_ne_one _
  rw [swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) he]

theorem pick_sign (i : Fin (n+2)) (τ : Perm (Fin n)) :
    Perm.sign (pick i 0 τ) = (if i = 0 then (1 : ℤˣ) else -1) * Perm.sign τ := by
  simp only [pick,Perm.decomposeFin.symm_sign,ite_true,one_mul]

theorem sum_pick (F : Perm (Fin (n+2)) → K) :
    ∑ σ, F σ = ∑ i, ∑ j, ∑ τ, F (pick i j τ) := by
  rw [← Equiv.sum_comp Perm.decomposeFin.symm F,Fintype.sum_prod_type]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← Equiv.sum_comp Perm.decomposeFin.symm
    (fun σ : Perm (Fin (n+1)) => F (Perm.decomposeFin.symm (i,σ))),Fintype.sum_prod_type]
  rfl

theorem sum_pick_pair (F : Perm (Fin (n+2)) → K)
    (h : ∀ σ : Perm (Fin (n+2)), F σ ≠ 0 →
      (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0)) :
    ∑ σ, F σ = (∑ τ, F (pick 0 0 τ)) + ∑ τ, F (pick 1 0 τ) := by
  have support (i : Fin (n+2)) (j : Fin (n+1)) (τ : Perm (Fin n))
      (hne : F (pick i j τ) ≠ 0) : (i = 0 ∨ i = 1) ∧ j = 0 := by
    have hx := h _ hne
    rw [pick_zero,pick_one] at hx
    rcases hx with ⟨rfl,hx⟩|⟨rfl,hx⟩
    · refine ⟨Or.inl rfl,?_⟩
      rw [swap_self,Equiv.refl_apply,← Fin.succ_zero_eq_one] at hx
      exact Fin.succ_injective _ hx
    · refine ⟨Or.inr rfl,?_⟩
      have hy : j.succ = (1 : Fin (n+2)) := (Equiv.swap 0 1).injective
        (hx.trans (Equiv.swap_apply_right _ _).symm)
      rw [← Fin.succ_zero_eq_one] at hy
      exact Fin.succ_injective _ hy
  rw [sum_pick F]
  have he (i : Fin (n+2)) :
      (∑ j, ∑ τ, F (pick i j τ)) = ∑ τ, F (pick i 0 τ) := by
    refine sum_eq_single 0 (fun j _ hj => ?_) (by simp)
    refine sum_eq_zero (fun τ _ => ?_)
    by_contra hn
    exact hj (support _ _ _ hn).2
  simp_rw [he]
  have hh : ({0,1} : Finset (Fin (n+2))) ⊆ univ := subset_univ _
  rw [← sum_subset hh (f := fun i => ∑ τ, F (pick i 0 τ)) (fun i _ hi => ?_),
    sum_insert (by simp),sum_singleton]
  refine sum_eq_zero (fun τ _ => ?_)
  by_contra hn
  exact hi (by simpa using (support _ _ _ hn).1)

theorem alt_prepend {m : ℕ} (P : Coeff K n) (f : Fin (n+2) → ℕ)
    (hs : f 0 + f 1 = m)
    (hu : ∀ i j : Fin (n+2), i ≠ j → f i + f j = m →
      (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) :
    alternating (prepend m P) f =
      ((-1 : K)^f 1 - (-1 : K)^f 0) * alternating P (tail₂ f) := by
  unfold alternating
  have hz (σ : Perm (Fin (n+2))) (h : ((Perm.sign σ : ℤ) : K) * prepend m P (f ∘ σ) ≠ 0) :
      (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) :=
    hu _ _ (σ.injective.ne Fin.zero_ne_one) (prepend_support (mul_ne_zero_iff.mp h).2).1
  rw [sum_pick_pair _ hz, ← sum_add_distrib,mul_sum]
  refine sum_congr rfl (fun τ _ => ?_)
  have h₁ : (1 : Fin (n+2)) ≠ 0 := Fin.zero_ne_one.symm
  have hr : f 1 + f 0 = m := (Nat.add_comm _ _).trans hs
  simp only [prepend,pick_sign,pick_tail f 0 τ (Or.inl rfl),pick_tail f 1 τ (Or.inr rfl),
    Function.comp_apply,pick_zero,pick_one,Fin.succ_zero_eq_one,swap_self,Equiv.refl_apply,
    swap_apply_right,ite_true,ite_eq_right h₁,ite_eq_left hs,ite_eq_left hr,neg_mul,one_mul,
    Units.val_neg,Int.cast_neg]
  ring


theorem target_unique {s : ℕ} (hs : 2*n+3 < s) (i j : Fin (n+3)) (h : i ≠ j)
    (he : target (n+2) s i + target (n+2) s j = 2*n+3) :
    (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
  have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
  have hp : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) := by
    unfold target at he
    split_ifs at he <;> omega
  rcases hp with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact Or.inl ⟨Fin.ext hi, Fin.ext (by simpa using hj)⟩
  · exact Or.inr ⟨Fin.ext (by simpa using hi), Fin.ext hj⟩

theorem target_step {s : ℕ} (hs : 2*n+3 < s) (P : Coeff K (n+1)) :
    alternating (prepend (2*n+3) P) (target (n+2) s) =
      2 * (-1 : K)^(n+1) * alternating P (target n s) := by
  have h₀ : target (n+2) s 0 = n+2 := by simp [target]
  have h₁ : target (n+2) s 1 = n+1 := by simp [target]
  have ht : tail₂ (target (n+2) s) = target n s := by
    funext i
    simp only [tail₂,target,Fin.val_succ]
    split_ifs <;> omega
  rw [alt_prepend P _ (by rw [h₀,h₁]; omega) (target_unique hs),ht,h₀,h₁,
    pow_succ (-1 : K) (n+1),mul_neg_one,sub_neg_eq_add,two_mul]

theorem triangular_step (n : ℕ) :
    (∑ i : Fin (n+3), i.val) = 2*n+3 + ∑ i : Fin (n+1),i.val := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, sum_add_distrib, sum_const,card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]
  omega

theorem Good.prepend {s : ℕ} {P : Coeff K (n+1)} (h : Good P s)
    (hs : 2*n+3 < s) (h₂ : (2 : K) ≠ 0) :
    Good (prepend (2*n+3) P) s := by
  refine ⟨h.ann.prepend _,?_,?_,?_⟩
  · rw [triangular_step,Nat.add_assoc (2*n+3)]
    exact h.degree.prepend _
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact (prepend_fst P (2*n+3)).mono hs.le
    refine Fin.cases ?_ (fun k => ?_) j
    · rw [Fin.succ_zero_eq_one]
      exact (prepend_snd P (2*n+3)).mono hs.le
    · exact (h.bound k).prepend _
  · rw [target_step hs]
    exact mul_ne_zero (mul_ne_zero h₂ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) h.hook

end Restricted.Uniform
