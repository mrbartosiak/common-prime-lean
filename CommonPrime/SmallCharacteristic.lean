module

public import CommonPrime.Orthogonality
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset Complex

private theorem exp_quadratic_remainder (x : ℝ) (hx : |x| ≤ 1) :
    ‖Complex.exp ((x:ℂ)*I) - (1+(x:ℂ)*I-((x^2/2:ℝ):ℂ))‖ ≤ x^2/4 := by
  let z : ℂ := (x:ℂ)*I
  have hn : ‖z‖ = |x| := by simp [z,Real.norm_eq_abs]
  have h := Complex.exp_bound (x := z) (n := 3) (hn ▸ hx) (by decide)
  have he : ∑ j ∈ range 3, z^j/(j.factorial:ℂ) = 1+(x:ℂ)*I-((x^2/2:ℝ):ℂ) := by
    norm_num [Finset.sum_range_succ,z,mul_pow,Complex.I_sq]
    ring
  rw [he,hn] at h
  norm_num [Nat.factorial] at h
  change ‖Complex.exp z - _‖ ≤ _
  push_cast
  nlinarith only [h,mul_le_mul_of_nonneg_left hx (sq_nonneg |x|),sq_abs x,sq_nonneg x]

/-- At small argument, the quadratic term of a centered bounded variable
contracts its characteristic function in proportion to its second moment. -/
theorem circle_char_contraction (f : Circle₁ → ℝ) (hf : Continuous f)
    (hmean : ∫ t, f t ∂haar₁ = 0) (u : ℝ) (hsmall : ∀ t, |u*f t| ≤ 1) :
    ‖charFun (haar₁.map f) u‖ ≤ Real.exp (-(u^2*(∫ t, (f t)^2 ∂haar₁))/4) := by
  let y (t : Circle₁) := u*f t
  let E (t : Circle₁) := Complex.exp ((y t:ℂ)*I)
  let Q (t : Circle₁) := 1+(y t:ℂ)*I-(((y t)^2/2:ℝ):ℂ)
  let V := ∫ t, (y t)^2 ∂haar₁
  have hy : Continuous y := continuous_const.mul hf
  have hE : Continuous E := by dsimp [E]; fun_prop
  have hQ : Continuous Q := by dsimp [Q]; fun_prop
  have integ {F : Type} [NormedAddCommGroup F] {g : Circle₁ → F} (hg : Continuous g) :
      Integrable g haar₁ := hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs : V ≤ 1 := by
    calc
      _ ≤ ∫ _ : Circle₁, (1:ℝ) ∂haar₁ := integral_mono (integ (hy.pow 2)) (integrable_const _) fun t ↦ by
        change (y t)^2 ≤ 1
        have hyt : |y t| ≤ 1 := hsmall t
        nlinarith [sq_abs (y t),mul_le_mul hyt hyt (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
      _ = _ := by simp
  have hV : V = u^2*(∫ t, (f t)^2 ∂haar₁) := by simp [V,y,mul_pow,integral_const_mul]
  have hz : (∫ t, y t ∂haar₁) = 0 := by simp [y,integral_const_mul,hmean]
  have hq : (∫ t, Q t ∂haar₁) = ((1-V/2:ℝ):ℂ) := by
    dsimp only [Q]
    rw [integral_sub (integ (by fun_prop)) (integ (by fun_prop)),
      integral_add (integrable_const _) (integ (by fun_prop)),integral_const,
      integral_mul_const,integral_complex_ofReal,integral_complex_ofReal,hz,integral_div]
    simp [V]
  have hdiff : ‖(∫ t, E t ∂haar₁)-(∫ t, Q t ∂haar₁)‖ ≤ V/4 := by
    rw [← integral_sub (integ hE) (integ hQ)]
    apply (norm_integral_le_integral_norm ..).trans
    calc
      _ ≤ ∫ t, (y t)^2/4 ∂haar₁ := integral_mono (integ ((hE.sub hQ).norm)) (integ (by fun_prop))
        (fun t ↦ exp_quadratic_remainder _ (hsmall t))
      _ = _ := by rw [integral_div]
  have hcf : charFun (haar₁.map f) u = ∫ t, E t ∂haar₁ := by
    rw [charFun_apply_real,integral_map hf.measurable.aemeasurable (by fun_prop)]
    simp [E,y]
  rw [hcf,← hV]
  have b := norm_add_le ((∫ t, E t ∂haar₁)-(∫ t, Q t ∂haar₁)) (∫ t, Q t ∂haar₁)
  rw [sub_add_cancel,hq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1-V/2)] at b
  rw [hq] at hdiff
  linarith only [b,hdiff,Real.add_one_le_exp (-V/4)]

end CommonPrime
