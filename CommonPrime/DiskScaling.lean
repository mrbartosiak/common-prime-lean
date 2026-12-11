module

public import CommonPrime.DiskRotation
public import CommonPrime.DiskChord
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Complex MeasureTheory Set intervalIntegral

theorem diskCosCoeff_zero {R : ℝ} (hR : 0 ≤ R) : diskCosCoeff R 0 0 = Real.pi*R^2 := by
  unfold diskCosCoeff
  rw [← Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding _ _]
  have hs : Complex.measurableEquivRealProd ⁻¹' planeDisk R = Metric.closedBall (0:ℂ) R := by
    ext z; change z.re^2+z.im^2 ≤ R^2 ↔ _
    rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg z) hR,← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply,sq]
  simp [hs,Measure.real,ENNReal.toReal_ofReal hR,mul_comm]

/-- The nonzero coefficient at physical frequency (k,l) depends only on
its length, with exactly R² times the unit-disk chord transform. -/
theorem diskCosCoeff_chord {R : ℝ} (hR : 0<R) (k l : ℝ) :
    diskCosCoeff R k l = R^2*chordIntegral (2*Real.pi*Real.sqrt (k^2+l^2)*R) := by
  let q := Real.sqrt (k^2+l^2)
  let t := 2*Real.pi*q*R
  let f (x : ℝ) := 2*Real.sqrt (R^2-x^2)*Real.cos (2*Real.pi*(q*x))
  let g (s : ℝ) := Real.sqrt (s*(2-s))*Real.cos (t*(1-s))
  have fe (x : ℝ) : f (-x)=f x := by dsimp [f]; simp
  have hc : Continuous f := by unfold f; fun_prop
  have eq : diskCosCoeff R k l=∫ x in (-R)..R, f x := by
    rw [diskCosCoeff_slice hR.le,intervalIntegral.integral_of_le (by linarith : -R ≤ R),integral_Icc_eq_integral_Ioc]
  have reflected : (∫ x in (-R)..0, f x)=∫ x in (0:ℝ)..R, f x := by
    simpa [fe] using (intervalIntegral.integral_comp_neg f (a := 0) (b := R)).symm
  have scale : (∫ x in (0:ℝ)..R, f x)=R*(∫ u in (0:ℝ)..1, f (R*u)) := by
    simpa only [smul_eq_mul,mul_zero,mul_one] using (intervalIntegral.smul_integral_comp_mul_left f (a := 0) (b := 1) R).symm
  have subst (u : ℝ) : f (R*u)=(2*R)*g (1-u) := by
    dsimp [f,g,t]
    rw [show R^2-(R*u)^2=R^2*((1-u)*(2-(1-u))) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hR.le]
    rw [show 2*Real.pi*(q*(R*u))=2*Real.pi*q*R*(1-(1-u)) by ring]
    ring
  have changeVar := intervalIntegral.integral_comp_sub_left g (a := 0) (b := 1) 1
  simp only [sub_self,sub_zero] at changeVar
  rw [eq,← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ 0) (hc.intervalIntegrable 0 _),reflected,scale]
  simp_rw [subst]; rw [intervalIntegral.integral_const_mul,changeVar]
  change _ = R^2*(4*∫ s in (0:ℝ)..1, g s)
  ring

end CommonPrime
