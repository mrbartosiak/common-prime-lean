module

public import CommonPrime.PrincipalEndpoint
public import CommonPrime.DiskChord

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Complex MeasureTheory Set intervalIntegral

private def slopeWave (t x : ℝ) := chordSlope x • eAngular (-t) x
private def endpointMain (t : ℝ) := (Real.sqrt (Real.pi/t):ℂ)*Complex.exp (((-(Real.pi/4):ℝ):ℂ)*Complex.I)

private theorem slope_integral_bound {t : ℝ} (ht : 0<t) :
    ‖(∫ x in (0:ℝ)..1, slopeWave t x) - (Real.sqrt 2)⁻¹ • endpointMain t‖ ≤
      ((Real.sqrt 2)⁻¹+chordRem 1)*(2/t) := by
  let k := (Real.sqrt 2)⁻¹
  let E := ∫ x in (0:ℝ)..1, endpointWave 0 t x
  let Q := ∫ x in (0:ℝ)..1, chordRem x • eAngular (-t) x
  have hc : Continuous (eAngular (-t)) := by unfold eAngular; fun_prop
  have hr := chordRem_integrable.smul_continuousOn hc.continuousOn
  have hw : IntervalIntegrable (endpointWave 0 t) volume 0 1 := by
    have hh := (intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num : (-1:ℝ)< -(1/2:ℝ))).smul_continuousOn hc.continuousOn
    apply hh.congr_uIoo; intro x hx
    rw [uIoo_of_lt (by norm_num : (0:ℝ)<1)] at hx
    simp [endpointWave,endpointWeight,Real.sqrt_eq_rpow,Real.rpow_neg hx.1.le]
  have hsplit : (∫ x in (0:ℝ)..1, slopeWave t x) = k • E-Q := by
    change _ = k • (∫ x in (0:ℝ)..1, endpointWave 0 t x)-(∫ x in (0:ℝ)..1, chordRem x • eAngular (-t) x)
    have hkw : IntervalIntegrable (fun x ↦ k • endpointWave 0 t x) volume 0 1 := hw.smul k
    rw [← intervalIntegral.integral_smul,← intervalIntegral.integral_sub hkw hr]
    apply intervalIntegral.integral_congr_uIoo; intro x hx
    rw [uIoo_of_lt (by norm_num : (0:ℝ)<1)] at hx
    simp [slopeWave,chordSlope,chordRem_split hx.1 hx.2.le,k,endpointWave,endpointWeight,sub_smul,mul_comm]; ring
  rw [hsplit]
  change ‖k • E-Q-k • endpointMain t‖ ≤ _
  rw [show k • E-Q-k • endpointMain t=k • (E-endpointMain t)-Q by rw [smul_sub]; abel]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by dsimp [k]; positivity : 0≤k),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (finite_endpoint_bound ht) (by dsimp [k]; positivity))
    (by simpa [Q,abs_of_pos ht] using chordRem_fourier_bound (-t) (neg_ne_zero.mpr ht.ne'))

/-- Leading oscillation of the exact real disk chord with the phase -3π/4.
Multiplication by t leaves a uniform O(1/t) error. -/
theorem chord_asymptotic {t : ℝ} (ht : 0<t) :
    |t*chordIntegral t - 4*(Real.sqrt 2)⁻¹*Real.sqrt (Real.pi/t)*Real.cos (t-3*Real.pi/4)| ≤
      4*((Real.sqrt 2)⁻¹+chordRem 1)*(2/t) := by
  let z := Complex.exp ((t:ℂ)*Complex.I)
  let A := ∫ x in (0:ℝ)..1, slopeWave t x
  let k := (Real.sqrt 2)⁻¹
  have hz : ‖z‖=1 := by simp [z,Complex.norm_exp]
  have hs : ∫ x in (0:ℝ)..1, chordSlope x*Real.sin (t*(1-x)) = (z*A).im := by
    have hc : Continuous (eAngular (-t)) := by unfold eAngular; fun_prop
    have hv := chordSlope_integrable.smul_continuousOn hc.continuousOn
    have hi : IntervalIntegrable (fun x ↦ z*slopeWave t x) volume 0 1 := hv.const_mul z
    have he (x : ℝ) : (z*slopeWave t x).im = chordSlope x*Real.sin (t*(1-x)) := by
      rw [slopeWave,Complex.real_smul,mul_left_comm,Complex.im_ofReal_mul]
      unfold z eAngular
      rw [← Complex.exp_add,← Complex.exp_ofReal_mul_I_im]
      congr 3; push_cast; ring
    simp_rw [← he]
    change (∫ x in (0:ℝ)..1, RCLike.im (z*slopeWave t x)) = _
    rw [intervalIntegral_im hi,intervalIntegral.integral_const_mul]; rfl
  have main : (z*(k • endpointMain t)).im = k*Real.sqrt (Real.pi/t)*Real.cos (t-3*Real.pi/4) := by
    rw [Complex.real_smul,endpointMain,mul_left_comm z,Complex.im_ofReal_mul,mul_left_comm z,Complex.im_ofReal_mul]
    unfold z; rw [← Complex.exp_add,← mul_assoc,← add_mul,← Complex.ofReal_add,Complex.exp_ofReal_mul_I_im]
    rw [show t-3*Real.pi/4=(t+ -(Real.pi/4))-Real.pi/2 by ring,Real.cos_sub_pi_div_two]
  have he := (Complex.abs_im_le_norm (z*(A-k • endpointMain t))).trans_eq (by rw [norm_mul,hz,one_mul])
  rw [mul_sub,Complex.sub_im,main,← hs] at he
  rw [chordIntegral_parts]
  change |4*_ - 4*k*_*_| ≤ _
  rw [show 4*k*Real.sqrt (Real.pi/t)*Real.cos (t-3*Real.pi/4)=4*(k*Real.sqrt (Real.pi/t)*Real.cos (t-3*Real.pi/4)) by ring,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact (mul_le_mul_of_nonneg_left (he.trans (slope_integral_bound ht)) (by norm_num : (0:ℝ)≤4)).trans_eq (by ring)

end CommonPrime
