module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Complex MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

/-- Gaussian Fourier smoothing bounds the mass of a closed face strip at
every center and every positive width using the L¹ norm of the marginal
characteristic function. -/
theorem face_bound_of_integrable_charFun (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hφ : Integrable (charFun μ)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ y h : ℝ, 0<h →
      μ.real {x | |x-y| ≤ h} ≤ C*h := by
  let B := (Real.sqrt (2*Real.pi))⁻¹
  let J := ∫ t : ℝ, ‖charFun μ t‖
  let b := Real.exp (-(1:ℝ)/2)
  have B0 : 0 ≤ B := by dsimp [B]; positivity
  have b0 : 0 < b := Real.exp_pos _
  have J0 : 0 ≤ J := integral_nonneg (fun _ ↦ norm_nonneg _)
  refine ⟨B*J/b,by positivity,?_⟩
  intro y h hh
  let γ := gaussianReal 0 1
  let k (x : ℝ) := (x-y)/h
  let w (x : ℝ) := Real.exp (-(k x)^2/2)
  let F (x t : ℝ) := Complex.exp ((((k x)*t:ℝ):ℂ)*I)
  have Fint : Integrable (Function.uncurry F) (μ.prod γ) := by
    refine (integrable_const (1:ℝ)).mono' (by dsimp [F,k,Function.uncurry]; fun_prop) ?_
    exact ae_of_all _ (fun z ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have wint : Integrable w μ := by
    refine (integrable_const (1:ℝ)).mono' (by dsimp [w,k]; fun_prop) ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg (k x)])
  have wnon (x : ℝ) : 0 ≤ w x := (Real.exp_pos _).le
  have wF (x : ℝ) : (w x:ℂ) = ∫ t, F x t ∂γ := by
    have hc := charFun_gaussianReal (μ := 0) (v := 1) (k x)
    rw [charFun_apply_real] at hc
    simpa [F,γ,w,Complex.ofReal_exp,neg_div] using hc.symm
  have exchanged : (((∫ x, w x ∂μ):ℝ):ℂ) = ∫ t, ∫ x, F x t ∂μ ∂γ := by
    rw [← integral_complex_ofReal]
    simp_rw [wF]
    exact integral_integral_swap Fint
  have shifted (t : ℝ) : ‖∫ x, F x t ∂μ‖ = ‖charFun μ (t/h)‖ := by
    have eq (x : ℝ) : F x t =
        Complex.exp (((-(t/h)*y:ℝ):ℂ)*I)*Complex.exp (((t/h:ℝ):ℂ)*x*I) := by
      unfold F k
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [eq]
    rw [integral_const_mul,← charFun_apply_real,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  have upper : (∫ x, w x ∂μ) ≤ B*(h*J) := by
    calc
      _ = ‖(((∫ x, w x ∂μ):ℝ):ℂ)‖ := by
        rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg wnon)]
      _ ≤ ∫ t, ‖charFun μ (t/h)‖ ∂γ := by
        rw [exchanged]; simp_rw [← shifted]
        exact norm_integral_le_integral_norm _
      _ = ∫ t, gaussianPDFReal 0 1 t*‖charFun μ (t/h)‖ := by
        exact integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)
      _ ≤ ∫ t, B*‖charFun μ (t/h)‖ := by
        apply integral_mono_of_nonneg (ae_of_all _ (fun t ↦ mul_nonneg (gaussianPDFReal_nonneg ..) (norm_nonneg _)))
          ((hφ.norm.comp_div hh.ne').const_mul _)
        refine ae_of_all _ fun t ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have he : Real.exp (-t^2/2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg t])
        simpa [gaussianPDFReal,B] using mul_le_mul_of_nonneg_left he B0
      _ = _ := by rw [integral_const_mul,Measure.integral_comp_div (fun t ↦ ‖charFun μ t‖),abs_of_pos hh]; rfl
  let S := {x : ℝ | |x-y| ≤ h}
  have mS : MeasurableSet S := by dsimp [S]; measurability
  have lower : μ.real S*b ≤ ∫ x, w x ∂μ := by
    calc
      _ = ∫ x in S, b ∂μ := by simp
      _ ≤ ∫ x in S, w x ∂μ := by
        apply setIntegral_mono_on (integrable_const _).integrableOn wint.integrableOn mS
        intro x hx
        have ha : |k x| ≤ 1 := by dsimp only [k]; rw [abs_div,abs_of_pos hh,div_le_one hh]; exact hx
        apply Real.exp_le_exp.mpr
        nlinarith only [sq_abs (k x),mul_le_mul ha ha (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
      _ ≤ _ := setIntegral_le_integral wint (ae_of_all _ wnon)
  change μ.real S ≤ _
  rw [div_mul_eq_mul_div,le_div_iff₀ b0]
  linarith only [lower,upper]

end CommonPrime
