module

public import CommonPrime.DiskRecovery
public import CommonPrime.DiskRiskTransfer

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Filter
open scoped Topology

/-- Appendix A, cumulative sharp mean-square recovery for every fixed
positive integer scale, first taking the prime limit at fixed cutoff. -/
theorem disk_sharp_tail (a : ℕ) (ha : 0 < a) : SharpTail a :=
  sharpTail_of_movingApproximation ha (movingApproximation_disk a ha)

/-- Corollary 2. Both limits use the actual normalized closed-disk counts
at primes p≤T with p≡3 mod 4. -/
theorem actual_prime_risks :
    Tendsto (fun T ↦ primeAverage T (fun p ↦ (diskError 1 p - mean 1)^2)) atTop
      (𝓝 (‖centered 1‖^2)) ∧
    Tendsto (fun T ↦ primeAverage T (fun p ↦ affineError b p ^ 2)) atTop
      (𝓝 (∫ u, residual u^2 ∂phaseLaw)) :=
  prime_risks_of_moving (movingApproximation_disk 1 (by decide)) (movingApproximation_disk 2 (by decide))

/-- The actual prime risks have the same strict fractional reduction as the
limiting disk model. The enclosure holds at every sufficiently large T. -/
theorem actual_prime_fractional_reduction :
    let gain := fun T ↦
      let v := primeAverage T (fun p ↦ (diskError 1 p - mean 1)^2)
      (v - primeAverage T (fun p ↦ affineError b p ^ 2))/v
    Tendsto gain atTop (𝓝 ((‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2)) ∧
      ∀ᶠ T in atTop, 0.5129526 < gain T ∧ gain T < 0.5129530 :=
  prime_gain_of_moving (movingApproximation_disk 1 (by decide)) (movingApproximation_disk 2 (by decide))

end CommonPrime
