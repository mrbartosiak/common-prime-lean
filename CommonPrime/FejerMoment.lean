module

public import CommonPrime.FejerKernel

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset Set intervalIntegral

theorem fejer_neg (L : ℕ) (x : ℝ) : fejerKernel L (-x)=fejerKernel L x := by
  have he : fejerPoly L (-x) = star (fejerPoly L x) := by
    change _ = (starRingEnd ℂ) _
    simp [fejerPoly,mul_neg,osc_neg,map_sum]
  simp [fejerKernel,he]

private theorem half_dist {x : ℝ} (h : x ∈ Icc 0 (1/2:ℝ)) : integerDistance x = x := by
  rw [integerDistance,abs_sub_round_eq_min,Int.fract_eq_self.mpr ⟨h.1,by linarith [h.2]⟩,
    min_eq_left (by linarith [h.2])]

/-- First absolute moment of the positive trigonometric kernel on the centered
unit cell. The logarithm is harmless at the moving spectral cutoff. -/
theorem fejer_first_moment {L : ℕ} (hL : 2 ≤ L) :
    (∫ x in (-(1/2:ℝ))..(1/2:ℝ), |x| *fejerKernel L x) ≤ 2*(1+Real.log L)/L := by
  let c := (1:ℝ)/L
  let h (x : ℝ) := x*fejerKernel L x
  have lp : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have hc : 0<c := by dsimp [c]; positivity
  have hu : c≤1/2 := by dsimp [c]; rw [div_le_div_iff₀ lp (by norm_num)]; simp only [one_mul]; exact_mod_cast hL
  have ch : Continuous h := continuous_id.mul (fejer_continuous L)
  have near (x : ℝ) (hx : x ∈ Icc 0 c) : h x ≤ 1 := by
    change x*(‖fejerPoly L x‖^2/L) ≤ 1
    rw [← mul_div_assoc,div_le_one lp]
    calc
      _ ≤ c*(L:ℝ)^2 := mul_le_mul hx.2 (pow_le_pow_left₀ (norm_nonneg _) (fejer_poly_size L x) 2) (sq_nonneg _) hc.le
      _ = _ := by dsimp [c]; field_simp
  have far (x : ℝ) (hx : x ∈ Icc c (1/2:ℝ)) : h x ≤ c*x⁻¹ := by
    have xp := hc.trans_le hx.1
    have hb := fejer_poly_dist L x
    rw [half_dist ⟨xp.le,hx.2⟩] at hb
    change x*(‖fejerPoly L x‖^2/L) ≤ (1/L)*x⁻¹
    field_simp
    nlinarith only [pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) xp.le) hb 2]
  have hi (a b : ℝ) := ch.intervalIntegrable (μ := volume) a b
  have nearI := intervalIntegral.integral_mono_on hc.le (hi 0 c) intervalIntegrable_const near
  have hn : (0:ℝ) ∉ uIcc c (1/2:ℝ) := by rw [uIcc_of_le hu]; intro hx; linarith [hx.1]
  have fi : IntervalIntegrable (fun x : ℝ ↦ c*x⁻¹) volume c (1/2:ℝ) :=
    ((continuousOn_inv₀.mono (show uIcc c (1/2:ℝ) ⊆ {0}ᶜ from fun x hx hx0 ↦ hn (by simpa [show x=0 from hx0] using hx))).intervalIntegrable).const_mul c
  have farI := intervalIntegral.integral_mono_on hu (hi c _) fi far
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hc (by norm_num)] at farI
  simp at nearI
  have posI : (∫ x in (0:ℝ)..1/2, h x) ≤ (1+Real.log L)/L := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 c) (hi c _)]
    have he : (1/2:ℝ)/c = L/2 := by dsimp [c]; field_simp
    rw [he] at farI
    have hh := Real.log_le_log (by positivity : 0<(L:ℝ)/2) (by linarith : (L:ℝ)/2 ≤ L)
    apply (add_le_add nearI (farI.trans (mul_le_mul_of_nonneg_left hh hc.le))).trans_eq
    dsimp [c]; ring
  have fcont : Continuous (fun x : ℝ ↦ |x| *fejerKernel L x) := continuous_abs.mul (fejer_continuous L)
  have sym : (∫ x in (-(1/2:ℝ))..0, |x| *fejerKernel L x) =
      ∫ x in (0:ℝ)..1/2, |x| *fejerKernel L x := by
    have e := intervalIntegral.integral_comp_neg (fun x : ℝ ↦ |x| *fejerKernel L x) (a := 0) (b := 1/2)
    simpa [fejer_neg] using e.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (fcont.intervalIntegrable _ 0) (fcont.intervalIntegrable 0 _),sym]
  have eq : (∫ x in (0:ℝ)..1/2, |x| *fejerKernel L x)=∫ x in (0:ℝ)..1/2, h x := by
    apply intervalIntegral.integral_congr; intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
    simp [h,abs_of_nonneg hx.1]
  rw [eq,← two_mul,mul_div_assoc]; exact mul_le_mul_of_nonneg_left posI (by norm_num)

end CommonPrime
