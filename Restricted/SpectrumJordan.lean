module

public import Restricted.SpectrumIndependence

@[expose] public section
/-!
# Jordan bases for multiplication

Three forms are useful for the exterior calculation. A list of roots in a
finite field has one chain per residue. Distinct roots give an eigenbasis
indexed by the original list. A constant list gives a single full chain.
-/

namespace Restricted.Spectrum
open Polynomial Finset Module
noncomputable section

variable {K : Type*} [Field K] {n : ℕ} {M : End K (Fin n → K)} {x : Fin n → K}

/-- Explicit basis made of the polynomial chains for a chosen factorization. -/
theorem factored_basis {ι : Type*} [Fintype ι] {a : ι → K} {m : ι → ℕ}
    (hm : Monomial x M) (ha : Function.Injective a)
    (h : p x = ∏ b, (X - C (a b)) ^ m b) :
    ∃ B : Basis (Σ b : ι, Fin (m b)) K (Fin n → K),
      ∀ (b : ι) (j : Fin (m b)), M (B ⟨b,j⟩) = a b • B ⟨b,j⟩ +
        if h' : j.val+1 < m b then B ⟨b,⟨j.val+1,h'⟩⟩ else 0 := by
  classical
  have hc : Fintype.card (Σ b : ι, Fin (m b)) = finrank K (Fin n → K) := by
    rw [Fintype.card_sigma, finrank_fintype_fun_eq_card]
    simpa only [Fintype.card_fin] using factor_sum h
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ (chains_independent h ha) hc, ?_⟩
  intro b j
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank']
  exact chain_action hm h b j

theorem p_fiberwise [Fintype K] [DecidableEq K] (x : Fin n → K) :
    p x = ∏ a, (X - C a) ^ caps x a := by
  unfold p caps
  rw [← prod_fiberwise' univ x (fun a => X - C a)]
  simp only [prod_const]

theorem jordan_basis [Fintype K] [DecidableEq K] (hm : Monomial x M) :
    ∃ B : Basis (Σ a : K, Fin (caps x a)) K (Fin n → K),
      ∀ (a : K) (j : Fin (caps x a)), M (B ⟨a,j⟩) = a • B ⟨a,j⟩ +
        if h : j.val+1 < caps x a then B ⟨a,⟨j.val+1,h⟩⟩ else 0 :=
  factored_basis (a := id) (m := caps x) hm Function.injective_id (p_fiberwise x)

theorem distinct_basis (hx : Function.Injective x) (hm : Monomial x M) :
    ∃ B : Basis (Fin n) K (Fin n → K), ∀ i, M (B i) = x i • B i := by
  obtain ⟨B,hB⟩ := factored_basis (m := fun _ => 1) hm hx (by simp [p])
  refine ⟨B.reindex (Equiv.sigmaUnique (Fin n) (fun _ => Fin 1)), ?_⟩
  intro i
  rw [Basis.reindex_apply, Equiv.sigmaUnique_symm_apply, hB, dite_eq_right (by omega), add_zero]

theorem constant_basis (a : K) (hm : Monomial (fun _ : Fin n => a) M) :
    ∃ B : Basis (Fin n) K (Fin n → K), ∀ i, M (B i) = a • B i +
      if h : i.val+1 < n then B ⟨i.val+1,h⟩ else 0 := by
  obtain ⟨B,hB⟩ := factored_basis (a := fun _ : Unit => a) (m := fun _ => n) hm
    (fun _ _ _ => Subsingleton.elim ..) (by simp [p])
  let e : (Σ _ : Unit, Fin n) ≃ Fin n :=
    ⟨fun z => z.2, fun i => ⟨(),i⟩, by rintro ⟨⟨⟩,i⟩; rfl, fun _ => rfl⟩
  refine ⟨B.reindex e, ?_⟩
  intro i
  simp only [Basis.reindex_apply]
  exact hB () i

end
end Restricted.Spectrum
