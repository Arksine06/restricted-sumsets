module

public import Restricted.Basic
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace Restricted.Orbits
open Finset

def example11 : Finset ℕ := {0,1,2,4,5,7}
def example17 : Finset ℕ := {0,1,2,4,10,12,13,14}
def reduceMod (p : ℕ) (S : Finset ℕ) : Finset (ZMod p) := S.image fun x : ℕ => (x : ZMod p)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem ap11_card : (sums 3 (reduceMod 11 (range 6))).card = 10 := by decide +kernel
theorem ex11_card : (sums 3 (reduceMod 11 example11)).card = 10 := by decide +kernel
theorem ap17_card : (sums 3 (reduceMod 17 (range 8))).card = 16 := by decide +kernel
theorem ex17_card : (sums 3 (reduceMod 17 example17)).card = 16 := by decide +kernel

theorem third11 : ∀ x : ZMod 11, ∃ b : ZMod 11, b + b + b = x := by decide +kernel
theorem third17 : ∀ x : ZMod 17, ∃ b : ZMod 17, b + b + b = x := by decide +kernel

end Restricted.Orbits
