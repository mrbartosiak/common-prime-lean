module

public import CommonPrime

public section
#print axioms CommonPrime.norm_doubling
#print axioms CommonPrime.repDoubleEquiv
#print axioms CommonPrime.r₂_double
#print axioms CommonPrime.parts_spec
#print axioms CommonPrime.wave_coe
#print axioms CommonPrime.finite_split
#print axioms CommonPrime.shift_preserves
#print axioms CommonPrime.evenPrefix_shift
#print axioms CommonPrime.oddPrefix_shift
#print axioms CommonPrime.conditional_residual_zero
#print axioms CommonPrime.conditional_symmetry
#print axioms CommonPrime.conditional_mean
#print axioms CommonPrime.prediction_loss
#print axioms CommonPrime.r₂_power_bound
#print axioms CommonPrime.weight_energy
#print axioms CommonPrime.square_weight_summable
#print axioms CommonPrime.inner_mode
#print axioms CommonPrime.full_tendsto
#print axioms CommonPrime.centered_mean_zero
#print axioms CommonPrime.W_mean
#print axioms CommonPrime.residual_shift
#print axioms CommonPrime.model_conditional_symmetry
#print axioms CommonPrime.model_conditional_mean
#print axioms CommonPrime.model_prediction_loss
#print axioms CommonPrime.r₂_all_power_bounds
#print axioms CommonPrime.scaled_variances
#print axioms CommonPrime.gain_ratio
#print axioms CommonPrime.zeta_tail_box
#print axioms CommonPrime.beta_tail_box
#print axioms CommonPrime.floor_rpow_bounds
#print axioms CommonPrime.quotient_bounds
#print axioms CommonPrime.gain_box
#print axioms CommonPrime.Census.zero_gap
#print axioms CommonPrime.Census.root_congruence
#print axioms CommonPrime.Census.discriminant_ne_zero
#print axioms CommonPrime.Census.reindex_weight
#print axioms CommonPrime.Census.discriminant_window
#print axioms CommonPrime.closedCount_shells
#print axioms CommonPrime.inert_jump
#print axioms CommonPrime.diskPrefix_formula
#print axioms CommonPrime.two_prime_risks
#print axioms CommonPrime.omitted_product_box
#print axioms CommonPrime.product_rounding
#print axioms CommonPrime.Grid.totals_20000
#print axioms CommonPrime.Grid.z_grid
#print axioms CommonPrime.Grid.cube_grid
#print axioms CommonPrime.Grid.beta_grid
#print axioms CommonPrime.Grid.product_grid
#print axioms CommonPrime.zeta32_box
#print axioms CommonPrime.zeta3_box
#print axioms CommonPrime.beta_box
#print axioms CommonPrime.split_product_box
#print axioms CommonPrime.b_squared_box
#print axioms CommonPrime.gain_of_euler
#print axioms CommonPrime.Census.signed_root_average
#print axioms CommonPrime.Census.lift_card
#print axioms CommonPrime.Census.pair_window_card
#print axioms CommonPrime.Census.key_window
#print axioms CommonPrime.movingCutoff_interval
#print axioms CommonPrime.closed_minus_half
#print axioms CommonPrime.r₂_split_recurrence
#print axioms CommonPrime.r₂_prime_power_mul
#print axioms CommonPrime.r₂_factorization
#print axioms CommonPrime.Euler.disk_product
#print axioms CommonPrime.Euler.beta_product
#print axioms CommonPrime.Euler.zeta_product
#print axioms CommonPrime.Euler.full_local
#print axioms CommonPrime.Euler.square_local
#print axioms CommonPrime.full_energy_euler
#print axioms CommonPrime.square_energy_euler
#print axioms CommonPrime.variance_reduction_enclosure
#print axioms CommonPrime.prime_fractional_reduction
#print axioms CommonPrime.Census.radical_pair_count
#print axioms CommonPrime.Census.zero_pair_count
#print axioms CommonPrime.divisor_subpower
#print axioms CommonPrime.Census.weighted_census
#print axioms CommonPrime.normalized_closed_jump
#print axioms CommonPrime.cutoff_bounds
#print axioms CommonPrime.pointtail_of_popov
#print axioms CommonPrime.primes3_density
#print axioms CommonPrime.cumulative_implies_sharp
#print axioms CommonPrime.oscillation_distance
#print axioms CommonPrime.clippedKernel_bounds
#print axioms CommonPrime.dyadic_kernel_sum
#print axioms CommonPrime.upperBlock_gram
#print axioms CommonPrime.upperBlock_census_bound
#print axioms CommonPrime.divisor_square_sum
#print axioms CommonPrime.closedCount_le_box
#print axioms CommonPrime.block_weight_energy
#print axioms CommonPrime.block_weight_mass_sq
#print axioms CommonPrime.dyadic_prime_count_bounds
#print axioms CommonPrime.upperBlock_integer_estimate
#print axioms CommonPrime.upperBlock_prime_estimate
#print axioms CommonPrime.primes3_card_atTop
#print axioms CommonPrime.dyadic_to_cumulative
#print axioms CommonPrime.cumulative_of_dyadic
#print axioms CommonPrime.sum_dyadic_squares
#print axioms CommonPrime.upperBand_prime_estimate
#print axioms CommonPrime.upperBlock_sub_prefix
#print axioms CommonPrime.upperBand_sub_prefix
#print axioms CommonPrime.coherent_tail_uniform
#print axioms CommonPrime.upperLevels_cover
#print axioms CommonPrime.upperBand_parameters
#print axioms CommonPrime.movingUpper_rate
#print axioms CommonPrime.movingUpper_tendsto
#print axioms CommonPrime.irrational_root_sum
#print axioms CommonPrime.root_pair_separation
#print axioms CommonPrime.low_frequency_separation
#print axioms CommonPrime.low_frequency_approximant
#print axioms CommonPrime.low_frequency_harmonic
#print axioms CommonPrime.PrimeSum.vaughan_identity
#print axioms CommonPrime.PrimeSum.typeI_support
#print axioms CommonPrime.PrimeSum.typeI_coeff_bound
#print axioms CommonPrime.PrimeSum.typeII_support
#print axioms CommonPrime.PrimeSum.typeII_coeff_bound
#print axioms CommonPrime.PrimeSum.bilinear_block
#print axioms CommonPrime.PrimeSum.abel_bound
#print axioms CommonPrime.PrimeSum.log_harmonic_bound
#print axioms CommonPrime.PrimeSum.convolution_prefix
#print axioms CommonPrime.PrimeSum.typeI_exp_bound
#print axioms CommonPrime.PrimeSum.bilinear_short_box
#print axioms CommonPrime.PrimeSum.bilinear_strip
#print axioms CommonPrime.PrimeSum.typeII_exp_bound
#print axioms CommonPrime.PrimeSum.vaughan_exp_estimate
#print axioms CommonPrime.PrimeSum.cancellation_powers
#print axioms CommonPrime.PrimeSum.mangoldt_parameters
#print axioms CommonPrime.PrimeSum.mangoldt_cancellation
#print axioms CommonPrime.PrimeSum.proper_powers_error
#print axioms CommonPrime.PrimeSum.weighted_prime_cancellation
#print axioms CommonPrime.PrimeSum.residue3_projector
#print axioms CommonPrime.PrimeSum.residuePrefix_four
#print axioms CommonPrime.PrimeSum.unweighted_prime_cancellation
#print axioms CommonPrime.PrimeSum.disk_phase_prime_bound
#print axioms CommonPrime.PrimeSum.dyadic_phase_mean_bound
#print axioms CommonPrime.PrimeSum.prefix_phase_mean_zero
#print axioms CommonPrime.smallUpper_bound
#print axioms CommonPrime.annulus_shell_bound
#print axioms CommonPrime.translated_disk_shell
#print axioms CommonPrime.translated_disk_shell_index
#print axioms CommonPrime.shiftedCount_error
#print axioms CommonPrime.small_translation_bound
#print axioms CommonPrime.chord_endpoint_transform
#print axioms CommonPrime.chordRem_split
#print axioms CommonPrime.chordRem_fourier_bound
#print axioms CommonPrime.sampledCos_pair_limit
#print axioms CommonPrime.disk_prefix_test
#print axioms CommonPrime.finite_square_bound
#print axioms CommonPrime.lowCentered_bound
#print axioms CommonPrime.movingApproximation_of_popov
#print axioms CommonPrime.weight_tail_uniform
#print axioms CommonPrime.sharpTail_of_movingApproximation
#print axioms CommonPrime.sharpTail_of_popov
#print axioms CommonPrime.prime_risks_of_moving
#print axioms CommonPrime.prime_gain_of_moving
#print axioms CommonPrime.endpointWave_transform
#print axioms CommonPrime.endpointWave_tail
#print axioms CommonPrime.damped_endpoint_bound
#print axioms CommonPrime.finite_endpoint_bound
#print axioms CommonPrime.chordIntegral_parts
#print axioms CommonPrime.chord_asymptotic
#print axioms CommonPrime.planeDisk_slice
#print axioms CommonPrime.diskCosCoeff_rotate
#print axioms CommonPrime.diskCosCoeff_zero
#print axioms CommonPrime.diskCosCoeff_chord
#print axioms CommonPrime.disk_coefficient_remainder
#print axioms CommonPrime.fejer_mass
#print axioms CommonPrime.fejer_first_moment
#print axioms CommonPrime.diskCells_cover
#print axioms CommonPrime.shiftedCount_cell
#print axioms CommonPrime.blockMajorant_census_bound
#print axioms CommonPrime.blockMajorant_integer_estimate
#print axioms CommonPrime.blockMajorant_band_estimate
#print axioms CommonPrime.smallMajorant_blocks
#print axioms CommonPrime.fejer_fourier
#print axioms CommonPrime.radialFejer_bounds
#print axioms CommonPrime.radialFejer_loss
#print axioms CommonPrime.shell_reciprocal_sum
#print axioms CommonPrime.shiftedCount_periodization
#print axioms CommonPrime.cell_shift_bound
#print axioms CommonPrime.smoothDisk_error
#print axioms CommonPrime.smoothDisk_spectrum
#print axioms CommonPrime.sum_spectral_shells_pos
#print axioms CommonPrime.smooth_spectral_error
#print axioms CommonPrime.taperBlock_gram
#print axioms CommonPrime.taperCentered_upper
#print axioms CommonPrime.diskWindow_bounds
#print axioms CommonPrime.tapered_disk_approximation
#print axioms CommonPrime.squareTerm_tail_uniform
#print axioms CommonPrime.taper_low
#print axioms CommonPrime.taper_diff_split
#print axioms CommonPrime.movingApproximation_disk
#print axioms CommonPrime.disk_sharp_tail
#print axioms CommonPrime.actual_prime_risks
#print axioms CommonPrime.actual_prime_fractional_reduction

section
open CommonPrime MeasureTheory Filter
open scoped Topology

-- These type checks require both actual-prime conclusions without analytic premises.
example :
    Tendsto (fun T ↦ primeAverage T (fun p ↦ (diskError 1 p - mean 1)^2)) atTop
      (𝓝 (‖centered 1‖^2)) ∧
    Tendsto (fun T ↦ primeAverage T (fun p ↦ affineError b p ^ 2)) atTop
      (𝓝 (∫ u, residual u^2 ∂phaseLaw)) := actual_prime_risks

example :
    let gain := fun T ↦
      let v := primeAverage T (fun p ↦ (diskError 1 p - mean 1)^2)
      (v - primeAverage T (fun p ↦ affineError b p ^ 2))/v
    Tendsto gain atTop (𝓝 ((‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2)) ∧
      ∀ᶠ T in atTop, 0.5129526 < gain T ∧ gain T < 0.5129530 := actual_prime_fractional_reduction

end

namespace CommonPrime.Theorem3Audit
open ProbabilityTheory

theorem independence {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0 < a i) (_ : Function.Injective a) :
    iIndepFun (fun (s : Set.range (fun i ↦ inertSignature (a i))) (u : Phases)
        (i : {i : Fin d // inertSignature (a i) = s.val}) ↦ W (a i.val) u) phaseLaw :=
  (signature_subvectors_independent a ha).precomp Subtype.val_injective

theorem positive_covariance {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0 < a i) (_ : Function.Injective a)
    (i j : Fin d) (_ : i ≠ j) (hs : inertSignature (a i) = inertSignature (a j)) :
    0 < covariance (W (a i)) (W (a j)) phaseLaw :=
  positive_covariance_of_signature (ha i) (ha j) hs

end CommonPrime.Theorem3Audit

#print axioms CommonPrime.inertSignature_eq_iff
#print axioms CommonPrime.represented_iff_even_inert
#print axioms CommonPrime.signature_radical_of_represented
#print axioms CommonPrime.equal_signature_witness
#print axioms CommonPrime.inner_mode_cross
#print axioms CommonPrime.covariance_W
#print axioms CommonPrime.W_signature_factor
#print axioms CommonPrime.signaturePhases_independent
#print axioms CommonPrime.Theorem3Audit.independence
#print axioms CommonPrime.Theorem3Audit.positive_covariance
#print axioms CommonPrime.weight_bound_joint
#print axioms CommonPrime.weighted_energy_joint
#print axioms CommonPrime.weighted_coherent_joint
#print axioms CommonPrime.disk_coefficient_tails
#print axioms CommonPrime.haar_prefix_tail
#print axioms CommonPrime.dyadic_disk_prefix_tail
#print axioms CommonPrime.radicalField_degree
#print axioms CommonPrime.finite_radicals_independent
#print axioms CommonPrime.integerRadicalForm_ne_zero
#print axioms CommonPrime.radical_norm_separation
#print axioms CommonPrime.box_harmonic_bound
#print axioms CommonPrime.PrimeSum.typeII_row_energy
#print axioms CommonPrime.PrimeSum.box_mangoldt_bound
#print axioms CommonPrime.prime_block_mass
#print axioms CommonPrime.prime_circleBlock_sup
#print axioms CommonPrime.prime_circleBlock_second
#print axioms CommonPrime.fullValue_blocks
#print axioms CommonPrime.circle_char_contraction
#print axioms CommonPrime.PrimeSum.box_residue_prefix
#print axioms CommonPrime.PrimeSum.box_dyadic_prime
#print axioms CommonPrime.norm_charFun_fullValue
#print axioms CommonPrime.fullValue_charFun_tendsto
#print axioms CommonPrime.marginal_prime_contraction
#print axioms CommonPrime.dyadicSplit_mass
#print axioms CommonPrime.face_bound_of_integrable_charFun
#print axioms CommonPrime.marginal_charFun_decay
#print axioms CommonPrime.integrable_marginal_charFun
#print axioms CommonPrime.marginal_closed_face_bound
#print axioms CommonPrime.lawHeight_field
#print axioms CommonPrime.lawHeight_coefficients
#print axioms CommonPrime.signed_halving_bound
#print axioms CommonPrime.gridTest_error
#print axioms CommonPrime.phaseCharacter_prime
#print axioms CommonPrime.phaseCharacter_haar

namespace CommonPrime.Theorem3Audit
open Filter MeasureTheory
open scoped Asymptotics Classical

/-- The supremum over all axis-parallel rectangles for the cumulative sample at a real endpoint. -/
theorem rectangle_rate {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0 < a i) (_ : Function.Injective a) :
    (fun T : ℝ ↦ ⨆ R : Fin d → AxisInterval,
      |(((primes3 ⌊T⌋₊).filter (fun p ↦ (fun i ↦ diskError (a i) p) ∈
          Set.pi Set.univ (fun i ↦ (R i).carrier))).card : ℝ) / (primes3 ⌊T⌋₊).card -
        phaseLaw.real {u : Phases | (fun i ↦ W (a i) u) ∈ Set.pi Set.univ (fun i ↦ (R i).carrier)}|)
      =O[atTop] (fun T : ℝ ↦ (Real.log (Real.log T)) ^ (-(1/8 : ℝ))) :=
  joint_rectangle_discrepancy a ha

end CommonPrime.Theorem3Audit

#print axioms CommonPrime.familyLabels_card
#print axioms CommonPrime.fullValue_spectral
#print axioms CommonPrime.full_family_prime_box
#print axioms CommonPrime.SpectralBound.transfer
#print axioms CommonPrime.rectangle_polynomial
#print axioms CommonPrime.faceWidth_tail
#print axioms CommonPrime.family_face_penalty
#print axioms CommonPrime.family_haar_penalty
#print axioms CommonPrime.family_disk_penalty
#print axioms CommonPrime.rectangle_comparison
#print axioms CommonPrime.dyadic_rectangle_tests
#print axioms CommonPrime.dyadic_rectangle_rate
#print axioms CommonPrime.cumulative_signed_rate
#print axioms CommonPrime.cumulative_rectangle_rate
#print axioms CommonPrime.joint_rectangle_rate
#print axioms CommonPrime.joint_rectangle_discrepancy
#print axioms CommonPrime.Theorem3Audit.rectangle_rate
