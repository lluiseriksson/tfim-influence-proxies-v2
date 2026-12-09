/-
  AuditAxioms.lean
  Independent axiom audit for all 34 substantive theorems in TFIMInfluenceWitness.
  Confirms every endpoint uses strictly standard Lean axioms within
  [propext, Classical.choice, Quot.sound] with 0 sorry, 0 native_decide.
-/
import TFIMInfluenceWitness

open TFIMInfluenceWitness

-- Group A: Core exact rational & matrix lemmas (5)
#print axioms RatQ.cauchy_schwarz_fin
#print axioms RatQ.sq_nonneg_diff
#print axioms RatQ.weighted_pair_monotone_lb
#print axioms RatQ.rayleigh_quotient_nested_bounds
#print axioms mTrace_mul_comm

-- Group B: Section 2 — Open-TFIM Majorana algebra, covariance closure, & Z_2 trace distance (8)
#print axioms majorana_dephasing_adjoint_formula
#print axioms dephasing_cov_rhs_skew_symmetric
#print axioms amp_damp_cov_rhs_skew_symmetric
#print axioms tfim_n2_majorana_identities
#print axioms tfim_n2_dephasing_cov_closure_exact
#print axioms tfim_n2_amp_damp_cov_closure_exact
#print axioms parity_preserves_dephasing_and_amp_damp
#print axioms parity_even_single_qubit_trace_distance

-- Group C: Section 3 — Small-sample AICc/BIC penalties, curvature-span collinearity, & misspecification (7)
#print axioms aicc_penalty_gap_formula
#print axioms aicc_penalty_exact_values
#print axioms aicc_penalty_strictly_decreasing
#print axioms uniform_five_point_curvature_constant
#print axioms curvature_fraction_bound
#print axioms minimax_constant_exp_approximation
#print axioms monotone_misspecification_floor

-- Group D: Section 4 — KMS Davies ω = 0 Dirichlet form, parity decoupling, & Gronwall refutations (8)
#print axioms kmsInner_pos_definite
#print axioms omega0_dirichlet_commutator_identity
#print axioms full_davies_ge_omega0_floor
#print axioms parity_block_decoupling_kms_gram_and_dirichlet
#print axioms z2_odd_coupling_zero_diagonal_projection
#print axioms tfim_n2_x_coupling_s0_vanishes_exact
#print axioms max_rayleigh_does_not_imply_gronwall_witness
#print axioms non_invariant_subspace_breaks_gronwall_witness

-- Group E: Section 4.4-4.5 — Bogoliubov-fermion N-scaling & parity-split dilution bounds (8)
#print axioms bogoliubov_l1_sum_rule
#print axioms bogoliubov_l2_le_linf_bound
#print axioms even_sector_two_mode_commutator_bound
#print axioms infinite_temp_universal_commutator_bound
#print axioms l1_block_unitary_extremal_bound
#print axioms tfim_n2_z_coupling_exact_witness_values
#print axioms bdg_paramagnetic_norm_bound
#print axioms general_L_pauli_block_cauchy_schwarz_bound
