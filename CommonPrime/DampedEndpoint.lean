module

public import CommonPrime.ChordRemainder

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Complex MeasureTheory Set intervalIntegral Filter
open scoped Topology

def endpointWeight (ε x : ℝ) := (Real.sqrt x)⁻¹*Real.exp (-ε*x)

def endpointWave (ε t x : ℝ) := endpointWeight ε x • eAngular (-t) x

theorem endpointWave_norm (ε t x : ℝ) : ‖endpointWave ε t x‖=endpointWeight ε x := by
  rw [endpointWave,norm_smul,eAngular_norm,mul_one,Real.norm_eq_abs,abs_of_nonneg]
  unfold endpointWeight; positivity

theorem endpointWave_integrable {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    IntegrableOn (endpointWave ε t) (Ioi 0) := by
  have he := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ)< -(1/2:ℝ)) (by norm_num : (0:ℝ)<1) hε
  apply he.mono' (by unfold endpointWave endpointWeight eAngular; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [endpointWave_norm,endpointWeight,Real.sqrt_eq_rpow,Real.rpow_neg (le_of_lt (show 0<x from hx))]
  simp

theorem endpointWave_transform {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    (∫ x in Ioi 0, endpointWave ε t x) = ((Real.pi:ℂ)/((ε:ℂ)+Complex.I*t))^(1/2:ℂ) := by
  rw [← chord_endpoint_transform (by simpa using hε : 0 < ((ε:ℂ)+Complex.I*t).re)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp only [endpointWave,endpointWeight,Complex.real_smul,eAngular,Complex.ofReal_mul,
    Complex.ofReal_exp,Complex.ofReal_neg,mul_assoc,← Complex.exp_add]
  congr 2; ring

theorem endpointWave_tail {ε t : ℝ} (hε : 0 < ε) (ht : t ≠ 0) :
    ‖∫ x in Ioi 1, endpointWave ε t x‖ ≤ 2/|t| := by
  have hh := (endpointWave_integrable hε t).mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1))
  have lim := (intervalIntegral_tendsto_integral_Ioi 1 hh (show Tendsto (fun b : ℝ ↦ b) atTop atTop from tendsto_id)).norm
  apply le_of_tendsto lim
  filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
  have mono : AntitoneOn (endpointWeight ε) (Icc 1 b) := by
    intro x hx y hy hxy
    unfold endpointWeight
    apply mul_le_mul
    · exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith [hx.1])) (Real.sqrt_le_sqrt hxy)
    · apply Real.exp_le_exp.mpr; nlinarith only [mul_nonneg hε.le (sub_nonneg.mpr hxy)]
    · positivity
    · positivity
  have hc : Continuous (eAngular (-t)) := by unfold eAngular; fun_prop
  obtain ⟨z,_,hz⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_antitoneOn hb
    (show 0 ≤ endpointWeight ε b by unfold endpointWeight; positivity) mono
    (hc.intervalIntegrable (μ := volume) 1 b)
  apply hz.trans
  calc
    _ ≤ 1*(2/|t|) := by
      apply mul_le_mul
      · simpa [endpointWeight] using (Real.exp_le_one_iff.mpr (by linarith : -ε ≤ 0))
      · simpa using eAngular_interval 1 z (-t) (neg_ne_zero.mpr ht)
      · positivity
      · norm_num
    _ = _ := one_mul _

theorem damped_endpoint_bound {ε t : ℝ} (hε : 0 < ε) (ht : t ≠ 0) :
    ‖(∫ x in (0:ℝ)..1, endpointWave ε t x)-((Real.pi:ℂ)/((ε:ℂ)+Complex.I*t))^(1/2:ℂ)‖ ≤ 2/|t| := by
  have hi := endpointWave_integrable hε t
  have hd : Disjoint (Ioc (0:ℝ) 1) (Ioi 1) := Set.disjoint_left.mpr (fun x hx hy ↦ (not_lt_of_ge hx.2) hy)
  have he := setIntegral_union hd measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set (Ioi_subset_Ioi (by norm_num : (0:ℝ)≤1)))
  rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ)≤1),endpointWave_transform hε t] at he
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),he,sub_add_cancel_left,norm_neg]
  exact endpointWave_tail hε ht

end CommonPrime
