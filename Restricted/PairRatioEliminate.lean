module

public import Restricted.PairRatioBase

@[expose] public section
/-! Elimination of three rows over any field. The arguments are
polynomial identities. No denominator is cleared in this file. -/
namespace Restricted.PairEntry.Ratio
variable {K : Type*} [Field K]


set_option maxHeartbeats 1200000 in
theorem interior {N D U V C A₁ A₂ B₂ : K}
    (hD : D ≠ 0)
    (r₀ : D*U - D*C = 0)
    (r₁ : (D-1)*A₁ - V - (D-2)*C = 0)
    (r₂ : (D-2)*A₂ - 2*B₂ - (D-4)*C = 0)
    (a₁ : (N-1)*A₁ = (N-1+D)*U)
    (a₂ : (N-2)*A₂ = (N-2+D)*A₁)
    (b₂ : (N-D+1)*V = (N+1)*B₂) :
    3*D*(D-2)*(D+1)*(N-1)*U = 0 := by
  have he : U = C := mul_left_cancel₀ hD (sub_eq_zero.mp r₀)
  subst C
  have e₁ : (N-1+D*(D-1))*U - (N-1)*V = 0 := by
    linear_combination (N-1)*r₁ - (D-1)*a₁
  have e₂ : ((D-2)*(N+D-1)*(N+D-2)*(N+1) - (D-4)*(N-1)*(N-2)*(N+1))*U -
      2*(N-D+1)*(N-1)*(N-2)*V = 0 := by
    linear_combination (N-1)*(N-2)*(N+1)*r₂ - (D-2)*(N-1)*(N+1)*a₂ -
      (D-2)*(N-2+D)*(N+1)*a₁ - 2*(N-1)*(N-2)*b₂
  linear_combination e₂ - 2*(N-D+1)*(N-2)*e₁

set_option maxHeartbeats 1600000 in
theorem boundary {N U V C A₂ A₃ B₂ B₃ : K}
    (r₁ : (N-1)*U - V - (N-2)*C = 0)
    (r₂ : (N-2)*A₂ - 2*B₂ - (N-4)*C = 0)
    (r₃ : (N-3)*A₃ - 3*B₃ - (N-6)*C = 0)
    (a₂ : (N-2)*A₂ = (2*N-2)*U)
    (a₃ : (N-3)*A₃ = (2*N-3)*A₂)
    (b₂ : V = (N+1)*B₂)
    (b₃ : 2*B₂ = (N+2)*B₃) :
    2*N^2*(N-4)*(N-1)*(N+1)^2*U = 0 := by
  have e₂ : 2*N*(N-1)*U + N*(5-N)*C = 0 := by
    linear_combination (N+1)*r₂ - (N+1)*a₂ - 2*b₂ - 2*r₁
  have e₃ : 2*N*(N-1)*(2*N^2+3*N-8)*U - N*(N-2)*(N^2-3*N-22)*C = 0 := by
    linear_combination (N-2)*(N+1)*(N+2)*r₃ - (N-2)*(N+1)*(N+2)*a₃ -
      (N+1)*(N+2)*(2*N-3)*a₂ - 3*(N-2)*(N+1)*b₃ - 6*(N-2)*b₂ - 6*(N-2)*r₁
  linear_combination -N*(N-2)*(N^2-3*N-22)*e₂ - N*(5-N)*e₃

end Restricted.PairEntry.Ratio
