module

public import CommonPrime.Geometric
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset intervalIntegral

def fejerPoly (L : ℕ) (x : ℝ) : ℂ := ∑ i ∈ range L, osc (i*x)
def fejerKernel (L : ℕ) (x : ℝ) : ℝ := ‖fejerPoly L x‖^2/L

theorem fejer_nonneg (L : ℕ) (x : ℝ) : 0 ≤ fejerKernel L x := by unfold fejerKernel; positivity
theorem fejer_continuous (L : ℕ) : Continuous (fejerKernel L) := by
  unfold fejerKernel fejerPoly osc; fun_prop

theorem integral_osc_int (k : ℤ) (a : ℝ) :
    (∫ x in a..a+1, osc (k*x)) = if k=0 then 1 else 0 := by
  split_ifs with hk
  · subst k; simp [osc]
  let w := (k:ℂ)*(2*Real.pi*Complex.I)
  have he (x : ℝ) : osc (k*x) = Complex.exp (w*x) := by
    unfold osc w; push_cast; congr 1; ring
  have hw : w ≠ 0 := by dsimp [w]; simp [hk,Real.pi_ne_zero]
  simp_rw [he]; rw [integral_exp_mul_complex hw,← he,← he,mul_add,mul_one,osc_add,osc_int,mul_one,sub_self,zero_div]

theorem fejer_expansion (L : ℕ) (x : ℝ) :
    (fejerKernel L x:ℂ) = (∑ i ∈ range L, ∑ j ∈ range L, osc (((i:ℤ)-j:ℤ)*x))/L := by
  rw [fejerKernel,Complex.ofReal_div,Complex.ofReal_pow,← Complex.mul_conj',fejerPoly,map_sum,sum_mul]
  push_cast
  congr 1; apply sum_congr rfl; intro i _
  rw [mul_sum]; apply sum_congr rfl; intro j _
  rw [sub_mul,sub_eq_add_neg,osc_add,osc_neg]; rfl

theorem fejer_mass {L : ℕ} (hL : 0<L) (a : ℝ) :
    (∫ x in a..a+1, fejerKernel L x) = 1 := by
  have he : (∫ x in a..a+1, (fejerKernel L x:ℂ)) = 1 := by
    simp_rw [fejer_expansion]
    rw [intervalIntegral.integral_div,intervalIntegral.integral_finsetSum]
    · have hrow (i : ℕ) (hi : i ∈ range L) :
          (∫ x in a..a+1, ∑ j ∈ range L, osc (((i:ℤ)-j:ℤ)*x))=1 := by
        rw [intervalIntegral.integral_finsetSum]
        · simp only [integral_osc_int,sub_eq_zero,Int.natCast_inj]
          simp [hi]
        · intro j _; apply Continuous.intervalIntegrable; unfold osc; fun_prop
      rw [sum_congr rfl hrow]
      simp [hL.ne']
    · intro i _; apply Continuous.intervalIntegrable; unfold osc; fun_prop
  rw [intervalIntegral.integral_ofReal] at he
  exact_mod_cast he

theorem fejer_poly_dist (L : ℕ) (x : ℝ) : ‖fejerPoly L x‖*integerDistance x ≤ 1/2 := by
  simpa [fejerPoly,Nat.Ico_zero_eq_range] using oscillation_distance 0 L x

theorem fejer_poly_size (L : ℕ) (x : ℝ) : ‖fejerPoly L x‖ ≤ L := by
  unfold fejerPoly; apply (norm_sum_le ..).trans_eq; simp [osc_norm]

end CommonPrime
