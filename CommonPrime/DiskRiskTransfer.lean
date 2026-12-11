module

public import CommonPrime.SharpTransfer
public import CommonPrime.RiskPrefixTest
public import CommonPrime.Gain

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Filter
open scoped Topology

/-- Corollary 2 reduced to the approximation of the closed disk by its
moving prefix, with all arithmetic of the prime sample discharged. -/
theorem prime_risks_of_moving (h₁ : MovingApproximation 1) (h₂ : MovingApproximation 2) :
    Tendsto (fun T ↦ primeAverage T (fun p ↦ (diskError 1 p - mean 1)^2)) atTop
      (𝓝 (‖centered 1‖^2)) ∧
    Tendsto (fun T ↦ primeAverage T (fun p ↦ affineError b p ^ 2)) atTop
      (𝓝 (∫ u, residual u^2 ∂phaseLaw)) := by
  have t₁ := sharpTail_of_movingApproximation (by decide : 0<1) h₁
  have t₂ := sharpTail_of_movingApproximation (by decide : 0<2) h₂
  constructor
  · simpa [affineError] using prime_risk_of_tail_and_prefix 0 t₁ t₂ (disk_prefix_test 0)
  · have hn : ‖centered 1 - b • centered 2‖^2 = ∫ u, residual u^2 ∂phaseLaw := by
      rw [norm_sq_model]; apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (centered 1) (b • centered 2),Lp.coeFn_smul b (centered 2)]
        with u hs hb
      simp only [hs,hb,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,residual,signal]
    rw [← hn]
    exact prime_risk_of_tail_and_prefix b t₁ t₂ (disk_prefix_test b)

theorem prime_gain_of_moving (h₁ : MovingApproximation 1) (h₂ : MovingApproximation 2) :
    let gain := fun T ↦
      let v := primeAverage T (fun p ↦ (diskError 1 p - mean 1)^2)
      (v - primeAverage T (fun p ↦ affineError b p ^ 2))/v
    Tendsto gain atTop (𝓝 ((‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2)) ∧
      ∀ᶠ T in atTop, 0.5129526 < gain T ∧ gain T < 0.5129530 := by
  obtain ⟨hc,hr⟩ := prime_risks_of_moving h₁ h₂
  have hn : ‖centered 1‖^2 ≠ 0 := by
    intro hz; have hh := variance_reduction_enclosure.1; rw [hz,div_zero] at hh; norm_num at hh
  have ht := (hc.sub hr).div hc hn
  exact ⟨ht,ht.eventually (Ioo_mem_nhds variance_reduction_enclosure.1 variance_reduction_enclosure.2)⟩

end CommonPrime
