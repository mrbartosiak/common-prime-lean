module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Complex MeasureTheory Set

/-- Laplace-Fourier transform of the inverse-square-root singularity
at each endpoint of a disk chord. The square-root branch is fixed by
the complex Gaussian integral on the right half-plane. -/
theorem chord_endpoint_transform {b : ℂ} (hb : 0 < b.re) :
    ∫ t : ℝ in Ioi 0, (((Real.sqrt t)⁻¹:ℝ):ℂ)*Complex.exp (-b*(t:ℂ)) =
      ((Real.pi:ℂ)/b)^(1/2:ℂ) := by
  rw [← integral_comp_rpow_Ioi_of_pos (by norm_num : (0:ℝ) < 2)]
  calc
    _ = ∫ x : ℝ in Ioi 0, (2:ℂ)*Complex.exp (-b*(x:ℂ)^2) := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro x hx
      have hp : 0 < x := hx
      norm_num only [Real.rpow_ofNat,show (2:ℝ)-1=1 by norm_num,Real.rpow_one,
        Real.sqrt_sq hp.le,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_ofNat,
        Complex.ofReal_inv,Complex.ofReal_pow]
      field_simp [Complex.ofReal_ne_zero.mpr hp.ne']
    _ = _ := by
      rw [integral_const_mul,integral_gaussian_complex_Ioi hb]; ring

end CommonPrime
