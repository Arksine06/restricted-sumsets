module

public import Restricted.StringData
public import Restricted.SpectrumModel
public import Restricted.FibersJordan

@[expose] public section
/-! Lower degree bound, allowing all root multiplicities. -/
namespace Restricted.Wedge
open Module Finset Polynomial Recovery
noncomputable section

variable (K : Type*) [Field K]

theorem bot_high (n k : ℕ) : ∀ t > (0 : ℤ), P K n k t (botV K n k) = 0 :=
  fun t ht => (P_bot K n k t).trans (ite_eq_right ht.ne)

theorem bot_low (n k : ℕ) : P K n k 0 (botV K n k) = botV K n k :=
  (P_bot K n k 0).trans (ite_eq_left rfl)

theorem any_degree (k l : ℕ) (hK : Good K (k*l)) (c : ℕ → K) (f : K[X]) (hf : f ≠ 0)
    (ha : aeval (rho k (companion K (k+l) c)) f = 0) : k*l+1 ≤ f.natDegree := by
  refine degree_bound (graded K (k+l) k c) (bot_high K (k+l) k) (bot_low K (k+l) k)
    (stringData K k l) hK (bot_ne_zero K _ (by omega)) hf ?_
  rw [Spectrum.act_eq_aeval, ha, LinearMap.zero_apply]

def extend {n : ℕ} (x : Fin n → K) (i : ℕ) : K :=
  if h : i < n then x ⟨i,h⟩ else 0

theorem prescribed {n : ℕ} (x : Fin n → K) :
    Spectrum.Monomial x (companion K n (coefs (extend K x) n)) := by
  have h : (fun i : Fin n => extend K x i.val) = x := by
    funext i
    simp [extend]
  have hm := monomial K n (extend K x)
  rw [h] at hm
  exact hm

end
end Restricted.Wedge

namespace Restricted.Projection
open Wedge Recovery

theorem degreeData : DegreeData := by
  intro q k l _ _ _ hp x
  exact any_degree (ZMod q) k l (good_of_char hp) (coefs (extend (ZMod q) x) (k+l)) _
    (exponentPolynomial_ne_zero x k) (exponent_annihilates k (prescribed _ x))

end Restricted.Projection
