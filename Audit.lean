module

public import Solution

@[expose] public section
-- Objects and statements used in the manuscript.
#print Restricted.sums
#print Restricted.positions
#print Restricted.AP
#print Restricted.Orbits.squareSet
#print Restricted.Orbits.B11
#print Restricted.Orbits.B17
#print Restricted.affineCopy
#print Restricted.classification
#print Restricted.parallelogram
#print Restricted.corrected
#print Restricted.extremalSets
#print Restricted.primeTorsion
#print Restricted.number
#check Restricted.corrected_classification
#check Restricted.count_by_h
#check Restricted.strict_classification
#check Restricted.strict_lower
#check Restricted.inner_progressions
#check Restricted.other_sizes
#print Restricted.Zero.IsMaximum
#print Restricted.Orbits.dilate
#print Restricted.Orbits.dilates
#print Restricted.Zero.DivisorResult
#print Restricted.Zero.divisorFamily
#print Restricted.Zero.divisorCount
#check Restricted.zero_divisors
#print Restricted.Zero.Result
#print Restricted.Zero.maxima
#print Restricted.Zero.family
#print Restricted.Zero.extras
#print Restricted.Zero.extraCount
#print Restricted.Orbits.centered
#check Restricted.zero_maximum

-- The main theorems and intermediate results at the section boundaries.
#print axioms Restricted.corrected_classification
#print axioms Restricted.fixed_classification
#print axioms Restricted.pair_classification
#print axioms Restricted.pair_prime
#print axioms Restricted.pair_projection
#print axioms Restricted.PairEntry.pair_minor
#print axioms Restricted.PairEntry.minor_test
#print axioms Restricted.PairEntry.coordinates
#print axioms Restricted.pair_four
#print axioms Restricted.Four.four_count
#print axioms Restricted.group_count
#print axioms Restricted.Count.stab11
#print axioms Restricted.Count.stab17
#print axioms Restricted.equality_count
#print axioms Restricted.count_by_h
#print axioms Restricted.strict_classification
#print axioms Restricted.strict_lower
#print axioms Restricted.inner_progressions
#print axioms Restricted.other_sizes
#print axioms Restricted.zero_divisors
#print axioms Restricted.Zero.complement_avoid
#print axioms Restricted.zero_maximum
#print axioms Restricted.classification_iff_shapes
#print axioms Restricted.prime_regular
#print axioms Restricted.fieldData
#print axioms Restricted.wedge_test
#print axioms Restricted.Wedge.diagonalData
#print axioms Restricted.Wedge.functional_detects
#print axioms Restricted.Wedge.graded
#print axioms Restricted.Recovery.recover
#print axioms Restricted.Recovery.telescoping
#print axioms Restricted.Uniform.full_dual_or_minor
#print axioms Restricted.Uniform.exists_dual
#print axioms Restricted.Certificates.verify_duals
#print axioms Restricted.Certificates.verify_minors
#print axioms Restricted.Spectrum.minors_replayed
#print axioms Restricted.Spectrum.minor_test
#print axioms Restricted.Spectrum.jordan_basis
#print axioms Restricted.Spectrum.model
#print axioms Restricted.Spectrum.spectral
#print axioms Restricted.sum_projection
#print axioms Restricted.Projection.degreeData
#print axioms Restricted.Projection.powerData
#print axioms Restricted.Projection.companion_entries
#print axioms Restricted.Projection.exponent_annihilates
#print axioms Restricted.Wedge.rho_frob
#print axioms Restricted.lift_progression
#print axioms Restricted.lift_from_11
#print axioms Restricted.lift_from_17
#print axioms Restricted.sufficient
#print axioms Restricted.Orbits.classify11
#print axioms Restricted.Orbits.classify17
#print axioms Restricted.Orbits.counts11
#print axioms Restricted.Orbits.counts17
#print axioms Restricted.Orbits.nonAP11
#print axioms Restricted.Orbits.nonAP17
#print axioms Restricted.Orbits.missingZero11
#print axioms Restricted.Orbits.missingZero17
#print axioms Restricted.Zero.exceptional11
#print axioms Restricted.Zero.exceptional17

-- Public Comparator targets, imported only from the proved side.
#print axioms RestrictedSumsets.lower_bound
#print axioms RestrictedSumsets.classification
#print axioms RestrictedSumsets.count_by_h
#print axioms RestrictedSumsets.zero_divisors
