module

public import Restricted.UniformFull

@[expose] public section
/-!
The rectangle extension adds a new slot of exponent zero and increments
each original exponent. On a tuple with exactly one zero at the front,
alternation over the remaining labels multiplies the old functional by
the factorial of the old number of labels. This factor is invertible.
-/
noncomputable section
namespace Restricted.Uniform
open Finset Equiv

variable {n k l s : ℕ} {K : Type*} [Field K]

theorem move_rotate (n s : ℕ) :
    move s (0 : Fin (n+1)) ∘ finRotate (n+1) =
      (fun i : Fin (n+1) => if i.val + 1 = n+1 then s else i.val+1) := by
  funext i
  rw [Function.comp_apply]
  unfold move
  by_cases hi : i = Fin.last n
  · subst i
    simp
  · have hne : finRotate (n+1) i ≠ 0 := by
      rw [← finRotate_last]
      exact (finRotate (n+1)).injective.ne hi
    have hval : i.val ≠ n := fun e => hi (Fin.ext e)
    rw [Function.update_of_ne hne,coe_finRotate_of_ne_last hi,ite_eq_right (by omega)]

theorem Dual.full {a : ℕ} (D : Dual K a s) (ha : 1 ≤ a) (hb : a ≤ s+1) :
    Nonempty (FullDual K a (s+1-a) s) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  refine ⟨⟨D.eval,D.swap,?_,fun f _ _ => D.ann f,?_⟩⟩
  · intro f hf
    obtain ⟨hin,hbound,_⟩ := D.support f hf
    exact ⟨hin,fun i => by have := hbound i; omega⟩
  · change (∑ i, D.eval (move s i)) ≠ 0
    rw [sum_eq_single 0]
    · intro he
      have hh := D.hook
      rw [← move_rotate n s,sign_perm D.swap,he,mul_zero] at hh
      exact hh rfl
    · intro i _ hi
      by_contra hn
      have hx := (D.support _ hn).2.1 i
      unfold move at hx
      rw [Function.update_self] at hx
      exact hi (Fin.ext (by rw [Fin.val_zero]; omega))
    · simp

/-- Embed a rectangle in one additional row, keeping its width. -/
def drop (f : Fin (n+1) → ℕ) : Fin n → ℕ := fun i => f i.succ - 1

def extendRaw (P : Coeff K n) : Coeff K (n+1) :=
  fun f => if f 0 = 0 then P (drop f) else 0

def extend (P : Coeff K n) : Coeff K (n+1) := alternating (extendRaw P)

theorem extend_zero (P : Coeff K n) (f : Fin (n+1) → ℕ) (h : ∀ i, f i ≠ 0) :
    extend P f = 0 := by
  refine sum_eq_zero fun σ _ => ?_
  rw [extendRaw,Function.comp_apply,ite_eq_right (h _),mul_zero]

theorem extend_support (D : FullDual K k l s) (h₂ : (2 : K) ≠ 0)
    (f : Fin (k+1) → ℕ) (hf : extend D.eval f ≠ 0) :
    Function.Injective f ∧ ∀ i, f i < k+1+l := by
  refine ⟨alt_injective hf h₂,?_⟩
  obtain ⟨σ,he⟩ := alt_support hf
  unfold extendRaw at he
  split at he
  next h =>
    intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    revert j
    refine Fin.cases ?_ (fun j => ?_)
    · change (f ∘ σ) 0 < _
      omega
    · have hb := (D.support _ he).2 j
      unfold drop at hb
      rw [Function.comp_apply] at hb
      omega
  next => exact (he rfl).elim

theorem sign_square (K : Type*) [Field K] (σ : Perm (Fin n)) :
    ((Perm.sign σ : ℤ) : K) * ((Perm.sign σ : ℤ) : K) = 1 := by
  rw [← Int.cast_mul,← Units.val_mul,Int.units_mul_self,Units.val_one,Int.cast_one]

theorem extend_top (D : FullDual K k l s) (f : Fin (k+1) → ℕ)
    (h₀ : f 0 = 0) (h₁ : ∀ i : Fin k, f i.succ ≠ 0) :
    extend D.eval f = (k.factorial : K) * D.eval (drop f) := by
  unfold extend alternating
  rw [← Equiv.sum_comp Perm.decomposeFin.symm (fun σ : Perm (Fin (k+1)) =>
    ((Perm.sign σ : ℤ) : K) * extendRaw D.eval (f ∘ σ)),Fintype.sum_prod_type,
    sum_eq_single 0]
  · have he (τ : Perm (Fin k)) :
        drop (f ∘ Perm.decomposeFin.symm (0,τ)) = drop f ∘ τ := by
      funext i
      simp [drop]
    have hs (τ : Perm (Fin k)) :
        ((Perm.sign (Perm.decomposeFin.symm (0,τ)) : ℤ) : K) *
          extendRaw D.eval (f ∘ Perm.decomposeFin.symm (0,τ)) = D.eval (drop f) := by
      have hz : (f ∘ Perm.decomposeFin.symm (0,τ)) 0 = 0 := by simp [h₀]
      rw [extendRaw,ite_eq_left hz,he,D.perm,Perm.decomposeFin.symm_sign,ite_eq_left rfl,one_mul,
        ← mul_assoc,sign_square,one_mul]
    simp_rw [hs]
    rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  · intro i _ hi
    refine sum_eq_zero fun τ _ => ?_
    have hx : f i ≠ 0 := by
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
      exact h₁ j
    rw [extendRaw,Function.comp_apply,Perm.decomposeFin_symm_apply_zero,ite_eq_right hx,mul_zero]
  · simp


theorem succ_pos {f : Fin (n+1) → ℕ} (hm : StrictMono f) (i : Fin n) :
    0 < f i.succ := lt_of_le_of_lt (Nat.zero_le _) (hm (Fin.succ_pos i))

theorem drop_mono {f : Fin (n+1) → ℕ} (hm : StrictMono f) : StrictMono (drop f) := by
  intro i j hij
  unfold drop
  have := succ_pos hm i
  have h := hm (Fin.succ_lt_succ_iff.mpr hij)
  omega

theorem drop_inc {f : Fin (n+1) → ℕ} (hm : StrictMono f) (i : Fin n) :
    drop (inc f i.succ) = inc (drop f) i := by
  funext j
  by_cases h : j = i
  · subst j
    rw [inc_self,drop,drop,inc_self]
    have := succ_pos hm i
    omega
  rw [inc_of_ne _ h,drop,drop,inc_of_ne _ ((Fin.succ_injective _).ne h)]

theorem extend_ann (D : FullDual K k l s) (f : Fin (k+1) → ℕ)
    (hm : StrictMono f) (hb : ∀ i, f i < k+1+l) :
    ∑ i, extend D.eval (inc f i) = 0 := by
  have hp (i j : Fin (k+1)) (hj : f j > 0) : inc f i j ≠ 0 := by
    by_cases h : j = i
    · subst j
      rw [inc_self]
      omega
    rw [inc_of_ne _ h]
    omega
  have hz : extend D.eval (inc f 0) = 0 := by
    refine extend_zero _ _ (Fin.cases (by simp) (fun j => hp _ _ (succ_pos hm j)))
  rw [Fin.sum_univ_succ,hz,zero_add]
  by_cases h₀ : f 0 = 0
  · have he (i : Fin k) : extend D.eval (inc f i.succ) =
        (k.factorial : K) * D.eval (inc (drop f) i) := by
      rw [extend_top D _ (by rw [inc_of_ne _ (Ne.symm i.succ_ne_zero),h₀])
        (fun j => hp _ _ (succ_pos hm j)),drop_inc hm i]
    have hd : (∑ i, D.eval (inc (drop f) i)) = 0 :=
      D.ann _ (drop_mono hm) (fun i => by
        unfold drop
        have := hb i.succ
        have hi := succ_pos hm i
        omega)
    simp_rw [he]
    rw [← mul_sum,hd,mul_zero]
  · refine sum_eq_zero fun i _ => extend_zero _ _ (fun j => hp _ _ ?_)
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero h₀) (hm.monotone (Fin.zero_le _))

theorem drop_move (s : ℕ) (i : Fin k) :
    drop (move s i.succ) = move s i := by
  funext j
  unfold drop move
  by_cases h : j = i
  · subst j
    rw [Function.update_self,Function.update_self,Fin.val_succ]
    omega
  rw [Function.update_of_ne ((Fin.succ_injective _).ne h),Function.update_of_ne h,
    Fin.val_succ,Nat.succ_sub_one]

theorem extend_detects (D : FullDual K k l s) (hs : 0 < s) (hf : (k.factorial : K) ≠ 0) :
    (∑ i : Fin (k+1), extend D.eval (move s i)) ≠ 0 := by
  have hp (i : Fin (k+1)) (j : Fin k) : move s i j.succ ≠ 0 := by
    unfold move
    by_cases h : j.succ = i
    · subst i
      rw [Function.update_self,Fin.val_succ]
      omega
    rw [Function.update_of_ne h,Fin.val_succ]
    omega
  have hz : extend D.eval (move s (0 : Fin (k+1))) = 0 := by
    refine extend_zero _ _ (Fin.cases ?_ (hp _))
    rw [move,Function.update_self]
    omega
  have he (i : Fin k) : extend D.eval (move s i.succ) =
      (k.factorial : K) * D.eval (move s i) := by
    rw [extend_top D _ (by rw [move,Function.update_of_ne (Ne.symm i.succ_ne_zero)]; rfl)
      (hp _),drop_move]
  rw [Fin.sum_univ_succ,hz,zero_add]
  simp_rw [he]
  rw [← mul_sum]
  exact mul_ne_zero hf D.detects

theorem nat_nonzero (K : Type*) [Field K] (m q : ℕ) [CharP K q] (hm : 0 < m)
    (hq : m < q) : (m : K) ≠ 0 :=
  fun h => Nat.not_le.mpr hq (Nat.le_of_dvd hm ((CharP.cast_eq_zero_iff K q m).mp h))

theorem factorial_nonzero (K : Type*) [Field K] (m q : ℕ) [CharP K q]
    (hq : m < q) : (m.factorial : K) ≠ 0 := by
  induction m with
  | zero => rw [Nat.factorial_zero,Nat.cast_one]; exact one_ne_zero
  | succ i ih =>
    rw [Nat.factorial_succ,Nat.cast_mul]
    exact mul_ne_zero (nat_nonzero K _ q (by omega) hq) (ih (by omega))

theorem FullDual.add_row (D : FullDual K k l s) (hs : 0 < s)
    (h₂ : (2 : K) ≠ 0) (hf : (k.factorial : K) ≠ 0) :
    Nonempty (FullDual K (k+1) l s) :=
  ⟨⟨extend D.eval,alt_swap _,extend_support D h₂,extend_ann D,extend_detects D hs hf⟩⟩

theorem FullDual.enlarge {a b : ℕ} (D : FullDual K a b s) (q : ℕ) [CharP K q]
    (ha : a ≤ k) (hb : b ≤ l) (hs : 0 < s) (hk : k < q) (hq : 2 < q) :
    Nonempty (FullDual K k l s) := by
  have h₂ : (2 : K) ≠ 0 := by simpa using nat_nonzero K 2 q (by decide) hq
  induction k,ha using Nat.le_induction with
  | base => exact D.widen hb
  | succ k h ih =>
    obtain ⟨D'⟩ := ih (by omega)
    exact D'.add_row hs h₂ (factorial_nonzero K k q (by omega))

end Restricted.Uniform
