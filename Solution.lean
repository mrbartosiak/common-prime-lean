module

public import CommonPrime
public import PalomarModel

public section
noncomputable section
namespace CommonPrime.Palomar
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology

open scoped Asymptotics Classical

theorem model_conditional_mean {d : ℕ} (J : Fin d → ℕ) :
    phaseLaw[⇑(centered 1) | observed J] =ᵐ[phaseLaw] signal :=
  CommonPrime.model_conditional_mean J

theorem model_conditional_symmetry {d : ℕ} (J : Fin d → ℕ) :
    ∀ᵐ u ∂phaseLaw, ∀ q : ℚ, phaseLaw[below q residual | observed J] u =
      phaseLaw[below q (-residual) | observed J] u :=
  CommonPrime.model_conditional_symmetry J

theorem model_prediction_loss {d : ℕ} (J : Fin d → ℕ) {g : Phases → ℝ}
    (hg : Measurable[observed J] g) (hi : MemLp g 2 phaseLaw) :
    ∫ u, (centered 1 u - g u)^2 ∂phaseLaw =
      (∫ u, residual u^2 ∂phaseLaw) + ∫ u, (signal u - g u)^2 ∂phaseLaw :=
  CommonPrime.model_prediction_loss J hg hi

theorem variance_reduction_enclosure :
    0.5129526 < (‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2 ∧
    (‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2 < 0.5129530 :=
  CommonPrime.variance_reduction_enclosure

theorem actual_prime_risks :
    Tendsto (fun T ↦ primeAverage T (fun p ↦ (diskError 1 p - mean 1)^2)) atTop
      (𝓝 (‖centered 1‖^2)) ∧
    Tendsto (fun T ↦ primeAverage T (fun p ↦ affineError b p ^ 2)) atTop
      (𝓝 (∫ u, residual u^2 ∂phaseLaw)) :=
  CommonPrime.actual_prime_risks

theorem actual_prime_fractional_reduction :
    let gain := fun T ↦
      let v := primeAverage T (fun p ↦ (diskError 1 p - mean 1)^2)
      (v - primeAverage T (fun p ↦ affineError b p ^ 2))/v
    Tendsto gain atTop (𝓝 ((‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2)) ∧
      ∀ᶠ T in atTop, 0.5129526 < gain T ∧ gain T < 0.5129530 :=
  CommonPrime.actual_prime_fractional_reduction

theorem independence {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0 < a i) (_ : Function.Injective a) :
    iIndepFun (fun (s : Set.range (fun i ↦ inertSignature (a i))) (u : Phases)
        (i : {i : Fin d // inertSignature (a i) = s.val}) ↦ W (a i.val) u) phaseLaw :=
  (signature_subvectors_independent a ha).precomp Subtype.val_injective

theorem positive_covariance {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0 < a i) (_ : Function.Injective a)
    (i j : Fin d) (_ : i ≠ j) (hs : inertSignature (a i) = inertSignature (a j)) :
    0 < covariance (W (a i)) (W (a j)) phaseLaw :=
  positive_covariance_of_signature (ha i) (ha j) hs

theorem rectangle_rate {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0 < a i) (_ : Function.Injective a) :
    (fun T : ℝ ↦ ⨆ R : Fin d → AxisInterval,
      |(((primes3 ⌊T⌋₊).filter (fun p ↦ (fun i ↦ diskError (a i) p) ∈
          Set.pi Set.univ (fun i ↦ (R i).carrier))).card : ℝ) / (primes3 ⌊T⌋₊).card -
        phaseLaw.real {u : Phases | (fun i ↦ W (a i) u) ∈ Set.pi Set.univ (fun i ↦ (R i).carrier)}|)
      =O[atTop] (fun T : ℝ ↦ (Real.log (Real.log T)) ^ (-(1/8 : ℝ))) :=
by
  let convert (R : Fin d → AxisInterval) : Fin d → CommonPrime.AxisInterval :=
    fun i ↦ ⟨(R i).lower, (R i).upper⟩
  have covers : Function.Surjective convert := fun B ↦
    ⟨fun i ↦ ⟨(B i).lower, (B i).upper⟩, rfl⟩
  let discrepancy (T : ℝ) (B : Fin d → CommonPrime.AxisInterval) :=
    |empiricalRect a (CommonPrime.primes3 ⌊T⌋₊) B - haarRect a B|
  change (fun T : ℝ ↦ ⨆ R, discrepancy T (convert R)) =O[atTop] lawRate
  simp only [covers.iSup_comp]
  exact joint_rectangle_discrepancy a ha

end CommonPrime.Palomar
