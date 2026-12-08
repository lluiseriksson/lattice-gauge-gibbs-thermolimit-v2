import LatticeGibbsThermlimit

/-!
# Axiom Audit for `LatticeGibbs` (ARR-2026-5SGNYDASRB9V9VF9 v2)

Prints `#print axioms` for all 35 main theorems across all 7 sections.
CI enforces zero `sorryAx`, zero `Lean.ofReduceBool`, and zero `Lean.trustCompiler`.
-/

-- Section 1: Ordered-Field Core, Bernoulli Inequality, & Geometric Sums
#print axioms LatticeGibbs.bernoulli_add_le_pow
#print axioms LatticeGibbs.geom_partial_sum_identity
#print axioms LatticeGibbs.geom_partial_sum_le
#print axioms LatticeGibbs.one_add_le_inv_one_sub

-- Section 2: Lattice Plaquette Geometry (d >= 2, N >= 3), Free-Box Embedding, & Z^d Action
#print axioms LatticeGibbs.plaquetteClosedDegree_eq
#print axioms LatticeGibbs.plaquette_degrees_d2_d4
#print axioms LatticeGibbs.torus_opposite_edge_distinct_iff
#print axioms LatticeGibbs.box_card_eq_N
#print axioms LatticeGibbs.box_injective_mod_N
#print axioms LatticeGibbs.window_injective_diam
#print axioms LatticeGibbs.box_seam_separation
#print axioms LatticeGibbs.zd_translation_group_laws
#print axioms LatticeGibbs.plaquette_step_linf_le_one
#print axioms LatticeGibbs.separated_plaquette_chain_lower_bound

-- Section 3: Exact Catalan Numbers & Rooted Plaquette-Animal Upper Bound
#print axioms LatticeGibbs.catalan_le_four_pow
#print axioms LatticeGibbs.plaquette_animal_bound_le_pow
#print axioms LatticeGibbs.plaquette_animal_bases_d2_d4

-- Section 4: Finite Polymer Partition Functions & Exact Algebraic Far-Gas Cancellation
#print axioms LatticeGibbs.polymerZ_cons_identity
#print axioms LatticeGibbs.polymerZ_eq_sum_compatible
#print axioms LatticeGibbs.polymerZ_perm_invariant
#print axioms LatticeGibbs.polymerZ_delete_any
#print axioms LatticeGibbs.gibbs_marked_cancellation

-- Section 5: Purely Algebraic Dobrushin / KP Strict Positivity (Z > 0) & Uniform Ratio Bounds
#print axioms LatticeGibbs.dobrushin_strict_pos_and_ratio
#print axioms LatticeGibbs.dobrushin_one_step_ratio_inv
#print axioms LatticeGibbs.dobrushin_subset_deletion_ratio
#print axioms LatticeGibbs.kp_implies_dobrushin_rational
#print axioms LatticeGibbs.free_box_seam_deletion_pos

-- Section 6: Exact Rational KP Threshold, SU(2) Non-Vacuity (d=2, d=3, d=4, All Real beta), & Nonconstancy
#print axioms LatticeGibbs.kp_scalar_criterion_iff
#print axioms LatticeGibbs.rational_exp_half_upper
#print axioms LatticeGibbs.su2_d2_kp_certificate
#print axioms LatticeGibbs.su2_d3_kp_certificate
#print axioms LatticeGibbs.su2_d4_kp_certificate
#print axioms LatticeGibbs.su2_wilson_energy_nonconstant

-- Section 7: Thermodynamic Limit, State Axioms, Full-Sequence Free-Box Squeezing, & Correlation Transfer
#print axioms LatticeGibbs.tendsTo_unique_and_state_axioms
#print axioms LatticeGibbs.full_sequence_free_boundary_limit
#print axioms LatticeGibbs.truncated_correlation_limit_transfer
#print axioms LatticeGibbs.geometric_modulus_vanish
