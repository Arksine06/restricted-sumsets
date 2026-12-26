module

public import Restricted.UniformPeak

@[expose] public section
noncomputable section
namespace Restricted.Uniform
open Finset Equiv

variable {n : ℕ} {K : Type*} [Field K]

/-! Three noncentral labels. Their coordinates occur in the order z₃,z₂,z₁,y. -/

def pair₃ (K : Type*) [Field K] : Coeff K 4 := prepend 5 (unitCoeff K 2)
def seed₃ (K : Type*) [Field K] : Coeff K 4 := edges 1 2 1 (pair₃ K)
def base₃ (K : Type*) [Field K] (s : ℕ) : Coeff K 4 :=
  edges 3 0 1 (edges 3 1 1 (edges 3 2 (s-2) (seed₃ K)))

theorem pair₃_at (K : Type*) [Field K] (f : Fin 4 → ℕ) (hs : f 0 + f 1 = 5)
    (h₁ : f 2 = 0) (h₂ : f 3 = 0) :
    pair₃ K f = (-1 : K) ^ (f 1) := by
  have hz : ∀ i, tail₂ f i = 0 := Fin.forall_fin_two.mpr ⟨h₁,h₂⟩
  unfold pair₃ prepend unitCoeff
  rw [ite_eq_left hs,ite_eq_left hz,mul_one]

theorem seed₃_at (K : Type*) [Field K] (f : Fin 4 → ℕ) (hs : f 0 + f 1 = 5)
    (h₂ : f 2 = 1) :
    seed₃ K (Function.update f 3 0) = -((-1 : K) ^ (f 1)) := by
  let g := Function.update f 3 0
  have h₀ : g 0 = f 0 := Function.update_of_ne (by decide) _ _
  have h₁ : g 1 = f 1 := Function.update_of_ne (by decide) _ _
  have h₂' : g 2 = 1 := (Function.update_of_ne (by decide) _ _).trans h₂
  have h₃ : g 3 = 0 := Function.update_self _ _ _
  have hc : pair₃ K (dec g 1) = 0 := by
    by_contra hn
    have hb : Bound (pair₃ K) 2 0 := (unit_bound K 2 0).prepend 5
    have hx := hb _ hn
    rw [dec_of_ne _ (by decide),h₂'] at hx
    omega
  have hd : pair₃ K (dec g 2) = (-1 : K) ^ (f 1) := by
    rw [pair₃_at K,dec_of_ne _ (by decide),h₁]
    · rw [dec_of_ne _ (by decide),dec_of_ne _ (by decide),h₀,h₁,hs]
    · rw [dec_self,h₂']
    · rw [dec_of_ne _ (by decide),h₃]
  change edge 1 2 (pair₃ K) g = _
  unfold edge variableMul
  rw [hc,hd,h₂',Nat.cast_one,one_mul,mul_zero,zero_sub]

theorem seed₃_one (K : Type*) [Field K] :
    Bound (seed₃ K) 2 1 :=
  ((unit_bound K 2 0).prepend 5).grow 1 2 1

theorem base₃_peak (K : Type*) [Field K] (s q : ℕ) [CharP K q] (hs : 8 ≤ s) (hq : s < q) :
    Peak (base₃ K s) (seed₃ K) 3 s := by
  have hb : Bound (seed₃ K) 3 0 := ((unit_bound K 2 1).prepend 5).keep
    (i := 1) (j := 2) (by decide) (by decide) 1
  have h₁ := (peak_zero hb).extend 2 (by decide) (s-2) q (by omega)
  have h₂ := h₁.extend 1 (by decide) 1 q (by omega)
  have h₃ := h₂.extend 0 (by decide) 1 q (by omega)
  rw [show 0 + (s-2) + 1 + 1 = s by omega] at h₃
  exact h₃

theorem base₃_bound (K : Type*) [Field K] (s : ℕ) (hs : 8 ≤ s) (i : Fin 4)
    (hi : i ≠ 3) (f : Fin 4 → ℕ) (hf : base₃ K s f ≠ 0) : f i < s := by
  fin_cases i
  · have ha : Bound (seed₃ K) 0 5 := (prepend_fst (unitCoeff K 2) 5).keep
      (i := 1) (j := 2) (by decide) (by decide) 1
    have hb := ha.keep (i := 3) (j := 2) (by decide) (by decide) (s-2)
    have hc := hb.keep (i := 3) (j := 1) (by decide) (by decide) 1
    exact lt_of_le_of_lt (hc.grow 3 0 1 f hf) (by omega)
  · have ha : Bound (seed₃ K) 1 6 := (prepend_snd (unitCoeff K 2) 5).grow 1 2 1
    have hb := ha.keep (i := 3) (j := 2) (by decide) (by decide) (s-2)
    have hc := hb.grow 3 1 1
    have hd := hc.keep (i := 3) (j := 0) (by decide) (by decide) 1 f hf
    exact lt_of_le_of_lt hd (by omega)
  · have ha := (seed₃_one K).grow 3 2 (s-2)
    have hb := ha.keep (i := 3) (j := 1) (by decide) (by decide) 1
    have hc := hb.keep (i := 3) (j := 0) (by decide) (by decide) 1 f hf
    exact lt_of_le_of_lt hc (by omega)
  · exact (hi rfl).elim

theorem target₃_one {s : ℕ} (hs : 8 ≤ s) (i : Fin 4) (h : target 3 s i ≤ 1) : i = 2 := by
  unfold target at h
  apply Fin.ext
  change i.val = 2
  split at h <;> omega

theorem base₃_good (K : Type*) [Field K] (s q : ℕ) [CharP K q] (hs : 8 ≤ s)
    (hq : s < q) (h₂ : (2 : K) ≠ 0) : Good (base₃ K s) s := by
  have hp := base₃_peak K s q hs hq
  have hb := base₃_bound K s hs
  have ha : Ann (seed₃ K) := ((unit_ann K 2).prepend 5).edges 1 2 1
  refine ⟨((ha.edges 3 2 (s-2)).edges 3 1 1).edges 3 0 1,?_,?_,?_⟩
  · have hd : Degree (seed₃ K) 6 := ((unit_degree K 2).prepend 5).edges 1 2 1
    rw [show (∑ i : Fin 4,i.val) + s = 6+(s-2)+1+1 by
      rw [show (∑ i : Fin 4,i.val) = 6 by decide]
      omega]
    exact ((hd.edges 3 2 (s-2)).edges 3 1 1).edges 3 0 1
  · intro i
    by_cases hi : i = 3
    · subst i
      exact hp.bound
    exact fun f hf => (hb i hi f hf).le
  · obtain ⟨c,hc,he⟩ := hp.at_top
    have h₀ : target 3 s 0 = 3 := rfl
    have h₁ : target 3 s 1 = 2 := rfl
    have hf : target 3 s 2 = 1 := rfl
    have htop : target 3 s 3 = s := rfl
    have hswap : (target 3 s ∘ Equiv.swap 0 1) 3 = s := by
      rw [Function.comp_apply,swap_apply_of_ne_of_ne (by decide) (by decide),htop]
    have hx : base₃ K s (target 3 s) = -c := by
      rw [he _ htop,seed₃_at K _ (by rw [h₀,h₁]) hf,h₁,neg_one_sq,mul_neg_one]
    refine alt_two ?_ (by rw [hx]; exact neg_ne_zero.mpr hc) ?_ h₂
    · intro σ h
      have hl := center_fixed _ htop hb σ h
      refine perm₄ σ hl (target₃_one hs _ ?_)
      rw [he _ (by rw [Function.comp_apply,hl,htop])] at h
      have hh := seed₃_one K _ (mul_ne_zero_iff.mp h).2
      rw [Function.update_of_ne (by decide)] at hh
      exact hh
    · rw [he _ hswap,seed₃_at K _ (by
        rw [Function.comp_apply,Function.comp_apply,swap_apply_left,swap_apply_right,h₀,h₁])
        (by rw [Function.comp_apply,swap_apply_of_ne_of_ne (by decide) (by decide),hf]),
        Function.comp_apply,swap_apply_right,h₀,hx,neg_neg,pow_succ (-1 : K) 2,neg_one_sq,
        one_mul,neg_neg,mul_one]

end Restricted.Uniform
