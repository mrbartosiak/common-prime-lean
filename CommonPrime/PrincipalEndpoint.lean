module

public import CommonPrime.DampedEndpoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Complex MeasureTheory Set intervalIntegral Filter
open scoped Topology

theorem finite_endpoint_continuous (t : ℝ) :
    ContinuousWithinAt (fun ε : ℝ ↦ ∫ x in (0:ℝ)..1, endpointWave ε t x) (Ioi 0) 0 := by
  apply continuousWithinAt_of_dominated_interval (bound := fun x ↦ x^(-(1/2:ℝ)))
  · exact Eventually.of_forall (fun ε ↦ by unfold endpointWave endpointWeight eAngular; fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    apply Eventually.of_forall; intro x hx
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ)≤1)] at hx
    rw [endpointWave_norm,endpointWeight,Real.sqrt_eq_rpow,Real.rpow_neg hx.1.le]
    apply mul_le_of_le_one_right (inv_nonneg.mpr (Real.rpow_nonneg hx.1.le _))
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt (show 0<ε from hε))) hx.1.le
  · exact intervalIntegrable_rpow' (by norm_num)
  · apply Eventually.of_forall; intro x _
    unfold endpointWave endpointWeight; fun_prop

private theorem pi_div_I {t : ℝ} (ht : 0 < t) :
    (Real.pi:ℂ)/(Complex.I*t)=((Real.pi/t:ℝ):ℂ)*(-Complex.I) := by
  rw [Complex.ofReal_div,div_eq_iff (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'))]
  field_simp [Complex.ofReal_ne_zero.mpr ht.ne']
  ring_nf; simp

theorem principal_endpoint {t : ℝ} (ht : 0 < t) :
    ((Real.pi:ℂ)/(Complex.I*t))^(1/2:ℂ) =
      (Real.sqrt (Real.pi/t):ℂ)*Complex.exp (((-(Real.pi/4):ℝ):ℂ)*Complex.I) := by
  have hp := div_pos Real.pi_pos ht
  rw [pi_div_I ht, Complex.mul_cpow (by
    rw [Complex.arg_ofReal_of_nonneg hp.le,Complex.arg_neg_I,zero_add]
    constructor <;> linarith [Real.pi_pos])]
  congr 1
  · rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hp.le]; push_cast; rfl
  · rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),Complex.log_neg_I]
    congr 1; push_cast; ring

/-- Finite interval version of the oscillatory endpoint transform with the
actual phase and a uniform remainder for every positive frequency. -/
theorem finite_endpoint_bound {t : ℝ} (ht : 0 < t) :
    ‖(∫ x in (0:ℝ)..1, endpointWave 0 t x)-
      (Real.sqrt (Real.pi/t):ℂ)*Complex.exp (((-(Real.pi/4):ℝ):ℂ)*Complex.I)‖ ≤ 2/t := by
  have den : (0:ℂ)+Complex.I*t ≠ 0 := by simp [ht.ne']
  have lim : ContinuousAt (fun ε : ℝ ↦ (Real.pi:ℂ)/((ε:ℂ)+Complex.I*t)) 0 := by
    apply ContinuousAt.div continuousAt_const (by fun_prop); simpa using den
  have cut : (Real.pi:ℂ)/(Complex.I*t) ∈ Complex.slitPlane := by
    rw [pi_div_I ht]; right; simpa using (div_pos Real.pi_pos ht).ne'
  have cp := (continuousAt_cpow_const (b := (1/2:ℂ)) cut)
  have hc : ContinuousAt (fun ε : ℝ ↦ ((Real.pi:ℂ)/((ε:ℂ)+Complex.I*t))^(1/2:ℂ)) 0 := by
    have cp' : ContinuousAt (fun z : ℂ ↦ z^(1/2:ℂ)) ((Real.pi:ℂ)/((↑(0:ℝ):ℂ)+Complex.I*t)) := by simpa using cp
    exact cp'.comp (f := fun ε : ℝ ↦ (Real.pi:ℂ)/((ε:ℂ)+Complex.I*t)) lim
  have he := ((finite_endpoint_continuous t).sub hc.continuousWithinAt).norm.tendsto
  rw [← principal_endpoint ht]
  apply le_of_tendsto (by simpa using he)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simpa [abs_of_pos ht] using damped_endpoint_bound (show 0<ε from hε) ht.ne'

end CommonPrime
