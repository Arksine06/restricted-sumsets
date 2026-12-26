module

public import Restricted.Enumeration
public import Restricted.ZeroDivisors

@[expose] public section
/-!
Restricted.strict_classification treats the interior range. The complete
statement Restricted.corrected_classification includes two summands.
Restricted.count_by_h counts all equality sets. Restricted.zero_divisors
classifies and counts maximum zero-avoiding sets for every positive
factorization of p-2. The shorter-sum specialization is given below.
-/
namespace Restricted

theorem zero_maximum {p k l : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (hl : k ≤ l)
    (hp : k*l+2 = p) : Zero.Result p k l :=
  Zero.result_of_regular prime_regular hk hl hp

end Restricted
