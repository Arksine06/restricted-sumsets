module

public import Restricted.Wedge
public import Restricted.FibersAction
public import Restricted.FibersLower
public import Restricted.SpectrumJordan

@[expose] public section
/-! The projected annihilator for the companion action. -/

open Module Polynomial exteriorPower
namespace Restricted.Projection
open Wedge

variable {q n : ℕ} [Fact q.Prime]
    {x : Fin n → ZMod q} {M : End (ZMod q) (Fin n → ZMod q)}

/-- Occupation bounds and the local degree increase yield a single
annihilating polynomial, including when several projected roots coincide. -/
theorem exponent_annihilates (k : ℕ) (hm : Spectrum.Monomial x M) :
    aeval (rho k M) (exponentPolynomial x k) = 0 := by
  obtain ⟨B,hB⟩ := Spectrum.jordan_basis hm
  have hchain : Blocks.Chain (x := x) B M := hB
  exact Blocks.annihilates_of_span (ιMulti (ZMod q) k) hchain (rho_apply k M)
    (ιMulti_span_of_span (ZMod q) k (Fin n → ZMod q) B.span_eq)

end Restricted.Projection
