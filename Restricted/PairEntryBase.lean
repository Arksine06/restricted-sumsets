module

public import Restricted.Tuples
public import Restricted.Recovery

@[expose] public section
/-!
# Two-summand coordinates

The coordinate is oriented. In particular it changes sign under exchanging
the indices and vanishes for a repeated index. The order of indices in
the wrapped terms is essential.
-/

namespace Restricted.PairEntry
noncomputable section

def H (K : Type*) [Field K] (t i j : ℕ) : K :=
  (Nat.factorial t : K) * ((j : K)-i) /
    ((Nat.factorial i : K) * (Nat.factorial j : K))

end
end Restricted.PairEntry
