module

public import CommonPrime.Coefficient
public import CommonPrime.Fourier

@[expose] public section
noncomputable section
namespace CommonPrime
open scoped Real

theorem weight_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

theorem weight_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, weight n ≤ C*(n : ℝ)^(-(5/8 : ℝ)) := by
  obtain ⟨K,hK⟩ := r₂_power_bound
  let c := (K : ℝ)^(1/16 : ℝ)
  refine ⟨c/π, by dsimp [c]; positivity, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [weight,Real.zero_rpow]
  have h : (r₂ n : ℝ)^16 ≤ (K : ℝ)*(n : ℝ)^2 := by exact_mod_cast hK n hn.ne'
  have hb := Real.rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ 1/16 by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast_mul (by positivity)] at hb
  norm_num at hb
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    weight n ≤ (c*(n : ℝ)^(1/8:ℝ))*(n : ℝ)^(-(3/4:ℝ))/π :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) Real.pi_pos.le
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hn']; norm_num; ring

theorem weight_energy : Summable (fun n : ℕ ↦ weight n ^ 2) := by
  obtain ⟨C,hC,h⟩ := weight_bound
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    ((Real.summable_nat_rpow.mpr (by norm_num : -(5/4 : ℝ) < -1)).mul_left (C^2))
  calc
    _ ≤ (C*(n : ℝ)^(-(5/8 : ℝ)))^2 := by gcongr; exacts [weight_nonneg _, h _]
    _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]; norm_num

/-- Absolute summability along all the square frequencies at fixed scale. -/
theorem square_weight_summable {a : ℕ} (ha : 0 < a) :
    Summable (fun n : {n : ℕ // IsSquare (a*n)} ↦ weight n.val) := by
  obtain ⟨C,hC,h⟩ := weight_bound
  let k (n : {n : ℕ // IsSquare (a*n)}) := harmonic (a*n.val)
  have he (n : {n : ℕ // IsSquare (a*n)}) : k n ^ 2 = a*n.val := by
    simpa [k, (parts_spec _).2.2.mpr n.property] using (parts_spec (a*n.val)).1
  have hi : Function.Injective k := by
    intro m n h
    apply Subtype.ext; apply Nat.eq_of_mul_eq_mul_left ha
    rw [← he m, ← he n, h]
  refine Summable.of_nonneg_of_le (fun n ↦ weight_nonneg _) (fun n ↦ (h n).trans ?_)
    (((Real.summable_nat_rpow.mpr (by norm_num : -(5/4 : ℝ) < -1)).comp_injective hi).mul_left
      (C*(a : ℝ)^(5/8 : ℝ)))
  have he' : (k n : ℝ)^2 = (a : ℝ)*(n.val : ℝ) := by exact_mod_cast he n
  have hc : ((k n : ℝ)^2)^(-(5/8 : ℝ)) = ((a : ℝ)*(n.val : ℝ))^(-(5/8 : ℝ)) :=
    congrArg (· ^ (-(5/8 : ℝ))) he'
  rw [← Real.rpow_natCast_mul (by positivity), Real.mul_rpow (by positivity) (by positivity)] at hc
  change _ ≤ (C * _) * ((k n : ℝ)^(-(5/4 : ℝ)))
  rw [← show (2 : ℝ) * -(5/8 : ℝ) = -(5/4 : ℝ) by norm_num]
  push_cast at hc
  rw [hc]
  have haa : 0 < (a : ℝ) := by exact_mod_cast ha
  rw [← mul_assoc, mul_assoc C, ← Real.rpow_add haa]; norm_num

end CommonPrime
