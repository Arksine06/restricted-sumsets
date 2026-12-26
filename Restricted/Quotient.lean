module

public import Restricted.ProjectionDegree
public import Restricted.FibersEntries

@[expose] public section
/-! Prime quotient rigidity including both the fiber and operator arguments. -/
namespace Restricted
open Wedge Recovery Projection
universe u

theorem Projection.powerData : Projection.PowerData := by
  intro q k l _ hk hl hp x
  let c := coefs (extend (ZMod q) x) (k+l)
  let Z := rho k (companion (ZMod q) (k+l) c)
  refine ⟨Module.End (ZMod q) (ExtSpace (ZMod q) (k+l) k), inferInstance, inferInstance,
    Z, ?_, ?_⟩
  · exact companion_entries hk hl hp c
  · exact exponent_annihilates k (prescribed _ x)

theorem sum_projection : SumProjection.{u} :=
  Projection.sumProjection_of_power Projection.degreeData Projection.powerData

end Restricted
