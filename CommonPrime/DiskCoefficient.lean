module

public import CommonPrime.DiskScaling
public import CommonPrime.ChordAsymptotic

@[expose] public section
noncomputable section
namespace CommonPrime
open Real

/-- Uniform nonzero disk coefficient, including its sign, phase and normalization.
The bound is independent of the physical radius R. -/
theorem disk_coefficient_remainder : ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 0 < R → ∀ k l : ℝ,
    let q := Real.sqrt (k^2+l^2)
    0 < q → |diskCosCoeff R k l-Real.sqrt R/(Real.pi*q*Real.sqrt q)*
      Real.cos (2*Real.pi*q*R-3*Real.pi/4)| ≤ C/q^2 := by
  let A := (Real.sqrt 2)⁻¹+chordRem 1
  have ha : 0 ≤ A := by unfold A chordRem; positivity
  refine ⟨2*A/Real.pi^2,by positivity,?_⟩
  intro R hR k l q hq
  let t := 2*Real.pi*q*R
  have ht : 0<t := by dsimp [t]; positivity
  have hpi : 0<Real.pi := Real.pi_pos
  have hs : Real.sqrt (Real.pi/t)=1/(Real.sqrt 2*Real.sqrt q*Real.sqrt R) := by
    rw [show Real.pi/t=1/(2*q*R) by dsimp [t]; field_simp,Real.sqrt_div (by norm_num),Real.sqrt_one,
      Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num)]
  have he : t*(Real.sqrt R/(Real.pi*q*Real.sqrt q)) =
      R^2*(4*(Real.sqrt 2)⁻¹*Real.sqrt (Real.pi/t)) := by
    rw [hs]; dsimp [t]
    have hr := Real.sq_sqrt hR.le
    have htwo := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have h₁ := Real.sqrt_pos.mpr hR
    have h₂ := Real.sqrt_pos.mpr hq
    have h₃ := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
    field_simp; grobner
  have hh := chord_asymptotic ht
  change _ ≤ 4*A*(2/t) at hh
  rw [diskCosCoeff_chord hR]
  change |R^2*chordIntegral t-Real.sqrt R/(Real.pi*q*Real.sqrt q)*Real.cos (t-3*Real.pi/4)| ≤ _
  apply le_of_mul_le_mul_left _ ht
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht,mul_sub,mul_left_comm t (R^2),← mul_assoc t (Real.sqrt R/(Real.pi*q*Real.sqrt q)),he,
    mul_assoc (R^2) (4*(Real.sqrt 2)⁻¹*Real.sqrt (Real.pi/t)),← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left hh (sq_nonneg R)).trans_eq
  dsimp [t]; field_simp; ring

end CommonPrime
