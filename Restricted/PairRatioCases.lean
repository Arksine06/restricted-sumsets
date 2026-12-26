module

public import Restricted.PairRatioEliminate
public import Mathlib.Tactic.NormNum

@[expose] public section
/-! Choice of rows and verification of the surviving factors. -/
namespace Restricted.PairEntry.Ratio
variable {K : Type*} [Field K]


variable {n d q : ℕ}

theorem sub_nz (K : Type*) [Field K] (q : ℕ) [CharP K q] (a b : ℕ) (h : b < a) (hq : a < q) :
    (a : K) - b ≠ 0 := by
  rw [← Nat.cast_sub h.le]
  exact nz K q (a-b) (by omega) (by omega)

theorem no_interior [CharP K q] (hn : 5 ≤ n) (hq : 2*n-2 < q)
    (hd : 3 ≤ d) (hdn : d < n) (S : System K n d) : False := by
  have r₀ := S.row (n-d-1) (n-1) 0 (by omega) (by omega) (by omega) (by omega)
  have r₁ := S.row (n-d) (n-2) 1 (by omega) (by omega) (by omega) (by omega)
  have r₂ := S.row (n-d+1) (n-3) 2 (by omega) (by omega) (by omega) (by omega)
  have a₁ := S.step (n-2) (n-1) (by omega) (by omega)
  have a₂ := S.step (n-3) (n-2) (by omega) (by omega)
  have b₂ := S.step (n-d) (n-d+1) (by omega) (by omega)
  norm_num at r₀ r₁ r₂
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at a₁
  rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat] at a₂
  rw [Nat.cast_add,Nat.cast_sub hdn.le,Nat.cast_one,
    show (n : K) - d + 1 + d = n + 1 by ring] at b₂
  have hd' := nz K q d (by omega) (by omega)
  have he := interior hd' r₀ r₁ r₂ a₁ a₂ b₂
  have h₃ : (3 : K) ≠ 0 := by simpa using nz K q 3 (by decide) (by omega)
  have h₂ : (d : K) - 2 ≠ 0 := by
    simpa using sub_nz K q d 2 (by omega) (by omega)
  have h₁ : (d : K) + 1 ≠ 0 := by
    simpa using nz K q (d+1) (by omega) (by omega)
  have h₀ : (n : K) - 1 ≠ 0 := by
    simpa using sub_nz K q n 1 (by omega) (by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₃ hd') h₂) h₁) h₀)
    (S.nz (n-1) (by omega)) he

theorem no_boundary [CharP K q] (hn : 5 ≤ n) (hq : 2*n-2 < q)
    (S : System K n n) : False := by
  have r₁ := S.row 0 (n-2) 1 (by omega) (by omega) (by omega) (by omega)
  have r₂ := S.row 1 (n-3) 2 (by omega) (by omega) (by omega) (by omega)
  have r₃ := S.row 2 (n-4) 3 (by omega) (by omega) (by omega) (by omega)
  have a₂ := S.step (n-3) (n-2) (by omega) (by omega)
  have a₃ := S.step (n-4) (n-3) (by omega) (by omega)
  have b₂ := S.step 0 1 (by omega) (by omega)
  have b₃ := S.step 1 2 (by omega) (by omega)
  norm_num at r₁ r₂ r₃ b₂ b₃
  rw [Nat.cast_sub (by omega : 2 ≤ n),Nat.cast_ofNat,
    show (n : K)-2+n = 2*n-2 by ring] at a₂
  rw [Nat.cast_sub (by omega : 3 ≤ n),Nat.cast_ofNat,
    show (n : K)-3+n = 2*n-3 by ring] at a₃
  rw [add_comm (1 : K)] at b₂
  rw [add_comm (2 : K)] at b₃
  have he := boundary r₁ r₂ r₃ a₂ a₃ b₂ b₃
  have h₂ : (2 : K) ≠ 0 := by simpa using nz K q 2 (by decide) (by omega)
  have hₙ := nz K q n (by omega) (by omega)
  have h₄ : (n : K) - 4 ≠ 0 := by
    simpa using sub_nz K q n 4 (by omega) (by omega)
  have h₁ : (n : K) - 1 ≠ 0 := by
    simpa using sub_nz K q n 1 (by omega) (by omega)
  have h₀ : (n : K) + 1 ≠ 0 := by
    simpa using nz K q (n+1) (by omega) (by omega)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h₂
    (pow_ne_zero _ hₙ)) h₄) h₁) (pow_ne_zero _ h₀)) (S.nz (n-2) (by omega)) he

end Restricted.PairEntry.Ratio
