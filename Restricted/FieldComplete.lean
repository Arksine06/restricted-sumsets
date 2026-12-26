module

public import Restricted.FieldBridge
public import Restricted.Functional
public import Restricted.Diagonal
public import Restricted.SpectrumMinors

@[expose] public section
/-! Complete the regular prime-field classification. -/
namespace Restricted
open Wedge Recovery Uniform Module Finset
noncomputable section

theorem wedge_test (K : Type*) [Field K] {q k l s : ℕ} [Fact q.Prime] [CharP K q]
    (hk : 3 ≤ k) (hl : k ≤ l) (hs : 2 ≤ s) (hn : s < k+l)
    (hq : k*l+1 < q) (h11 : ¬(q=11 ∧ k=3 ∧ l=3)) (h17 : ¬(q=17 ∧ k=3 ∧ l=5)) :
    let A := rho k (J K (k+l))
    let B := rho k (Wedge.F K (k+l))
    let ZH := rho k (H K (k+l))
    let D := rho k (wrap K (k+l) (s+1))
    let v := botV K (k+l) k
    Nonempty (Witness A B ZH D v (k*l) s) ∨
    ∃ r t : ExtSpace K (k+l) k →ₗ[K] K,
      r ((A^(k*l-s)) v) * t (variation A D v (k*l)) ≠
      t ((A^(k*l-s)) v) * r (variation A D v (k*l)) := by
  have hkl : k+l ≤ k*l := by
    have := Nat.mul_le_mul_right l hk
    omega
  rcases full_dual_or_minor K k l s q hk hl hs hn hq with hd | ⟨w,hw,ek,el,es⟩
  · obtain ⟨v⟩ := hd
    let d := diagonalData K (k+l) k s hn
    exact Or.inl ⟨{
      U := rho k (Wedge.F K (k+l) ^ s)
      L := functional v
      units := d.units
      coeff := d.coeff
      last := d.last
      head := d.head
      adjacent := d.adjacent
      decomp := d.decomp
      commute := d.commute
      shift := d.shift
      vanishes := functional_vanishes v
      detects := functional_detects v (by omega) (good_of_char hq) }⟩
  · subst k l s
    exact Or.inr (Spectrum.minor_test K (Fact.out : Nat.Prime q) w hw hq h11 h17)

theorem fieldData : FieldData := by
  intro q k l _ hk hl hq h11 h17 x hx
  let K := AlgebraicClosure (ZMod q)
  let ι := algebraMap (ZMod q) K
  let n := k+l
  let c := coefs (fun i => ι (x i)) n
  let v := botV K n k
  have hkl : k+l ≤ k*l := by
    have := Nat.mul_le_mul_right l hk
    omega
  have hg : Good K (k*l) := good_of_char hq
  refine ⟨{
    A := rho k (J K n)
    B := rho k (Wedge.F K n)
    H := rho k (H K n)
    D := fun d => rho k (wrap K n d)
    Z := rho k (companion K n c)
    P := P K n k
    v := v
    high := bot_high K n k
    low := bot_low K n k
    string := stringData K k l
    nonzero := bot_ne_zero K n (Nat.le_add_right _ _)
    nilpotent := J_nilpotent K k l
    graded := Wedge.graded K n k c
    spectral := Spectrum.spectral ι x hx (monomial K n (fun i => ι (x i))) k v
    models := ?_
    tests := ?_ }⟩
  · intro a d
    let y := fun i : ℕ => a+i*d
    obtain ⟨b,hb⟩ := Spectrum.model a d hkl hg (monomial K (k+l) y) v
    exact ⟨_,b,Wedge.graded K n k (coefs y n),hb⟩
  · intro i hi hin
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    rw [Nat.succ_sub_one, Nat.succ_sub_succ]
    exact wedge_test K hk hl (by omega) (by omega) hq h11 h17

theorem prime_regular : PrimeRegular := primeRegular_of_data fieldData

end
end Restricted
