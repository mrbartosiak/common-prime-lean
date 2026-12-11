module

public import CommonPrime.DiskPeriodization
public import CommonPrime.DiskStability
public import CommonPrime.RadialWeights
public import CommonPrime.DiskCoefficient

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Set Finset

private theorem fejer_period (L : ℕ) (k : ℤ) (x : ℝ) : fejerKernel L (k+x)=fejerKernel L x := by
  have he (j : ℕ) : osc (j*((k:ℝ)+x))=osc (j*x) := by
    rw [mul_add,osc_add,show (j:ℝ)*k=((j*k:ℤ):ℝ) by push_cast; rfl,osc_int,one_mul]
  simp [fejerKernel,fejerPoly,he]

theorem fejerPlane_fourier (L : ℕ) (u : ℝ × ℝ) :
    fejerPlane L u = ∑ z ∈ frequencies L ×ˢ frequencies L, planeFactor L z*
      Real.cos (2*Real.pi*(z.1*u.1+z.2*u.2)) := by
  have he (x : ℝ) : (osc x).re=Real.cos (2*Real.pi*x) := by
    unfold osc; rw [← Complex.exp_ofReal_mul_I_re]; congr 2; push_cast; ring
  have hc : (fejerPlane L u:ℂ)=∑ z ∈ frequencies L ×ˢ frequencies L,
      (planeFactor L z:ℂ)*osc (z.1*u.1+z.2*u.2) := by
    rw [fejerPlane,Complex.ofReal_mul,fejer_fourier,fejer_fourier,sum_product,sum_mul]
    apply sum_congr rfl; intro k _; rw [mul_sum]; apply sum_congr rfl; intro l _
    rw [osc_add]; simp [planeFactor]; ring
  have h := congrArg Complex.re hc
  simpa only [Complex.ofReal_re,Complex.re_sum,Complex.re_ofReal_mul,he] using h

/-- Finite Fourier expansion of the smoothed closed count. This equality
requires no convergence theorem for a disk indicator. -/
theorem smoothDisk_spectrum (X L : ℕ) :
    smoothDiskCount X L = ∑ z ∈ frequencies L ×ˢ frequencies L, planeFactor L z*
      diskCosCoeff (Real.sqrt X) z.1 z.2 := by
  rw [smoothDiskCount,shiftedCount_periodization X _ (continuous_fejerPlane L) (by
    intro z x; unfold fejerPlane latticePoint; simp [fejer_period])]
  simp_rw [fejerPlane_fourier]
  rw [integral_finsetSum]
  · apply sum_congr rfl; intro z _; rw [integral_const_mul]; rfl
  · intro z _; apply ContinuousOn.integrableOn_compact (planeDisk_compact (Real.sqrt_nonneg _)); fun_prop

end CommonPrime
