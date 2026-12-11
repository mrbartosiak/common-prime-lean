module

public import CommonPrime.VaughanEstimate
public import CommonPrime.DivisorMoment

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open ArithmeticFunction Finset Real
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Root-mean-square row coefficient allowance for all the Type II strips. -/
theorem typeII_row_energy (U M N : ℕ) (hM : 0 < M) (hMN : M ≤ N) :
    ∑ m ∈ Ico M (2*M), ‖(typeIICoeff U m:ℂ)‖^2 ≤
      (M:ℝ)*(2*(1+Real.log (2*(N:ℝ)))^2)^2 := by
  have pos : 0 < (M:ℝ) := by exact_mod_cast hM
  have npos : (1:ℝ) ≤ 2*N := by exact_mod_cast (show 1 ≤ 2*N by omega)
  have nonneg := Real.log_nonneg npos
  have lb : Real.log ((2*M:ℕ):ℝ) ≤ Real.log (2*(N:ℝ)) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.mul_le_mul_left 2 hMN
  calc
    _ ≤ ∑ m ∈ Ico M (2*M), (m.divisors.card:ℝ)^2 := by
      apply sum_le_sum
      intro m _
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (typeII_coeff_bound U m) 2
    _ ≤ ∑ m ∈ Icc 1 (2*M), (m.divisors.card:ℝ)^2 :=
      sum_le_sum_of_subset_of_nonneg (fun m hm ↦ mem_Icc.mpr
        ⟨hM.trans_le (mem_Ico.mp hm).1,(mem_Ico.mp hm).2.le⟩) (fun _ _ _ ↦ sq_nonneg _)
    _ ≤ _ := (divisor_square_sum (2*M)).trans (by
      push_cast
      apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (by have := Real.log_nonneg (show (1:ℝ) ≤ 2*M by exact_mod_cast (show 1 ≤ 2*M by omega)); linarith)
        (add_le_add_right (by simpa using lb) 1) 3) (by positivity : 0 ≤ 2*(M:ℝ)))
      have hp := pow_le_pow_right₀ (by linarith : 1 ≤ 1+Real.log (2*(N:ℝ))) (by decide : 3 ≤ 4)
      nlinarith only [mul_le_mul_of_nonneg_left hp pos.le,
        mul_nonneg pos.le (pow_nonneg (by linarith : 0 ≤ 1+Real.log (2*(N:ℝ))) 4)])

end CommonPrime.PrimeSum
