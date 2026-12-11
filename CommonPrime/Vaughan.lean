module

public import CommonPrime.DivisorMoment
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section
noncomputable section
namespace CommonPrime
namespace PrimeSum
open ArithmeticFunction Finset
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

def cutoff (U : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n ≤ U then f n else 0,by simp⟩
@[simp] theorem cutoff_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    cutoff U f n = if n ≤ U then f n else 0 := rfl

def remainder (U : ℕ) (f : ArithmeticFunction ℝ) := f-cutoff U f

theorem remainder_apply (U n : ℕ) (f : ArithmeticFunction ℝ) :
    remainder U f n = if U < n then f n else 0 := by
  change f n - (if n ≤ U then f n else 0) = _
  by_cases hn : n ≤ U <;> simp [hn,lt_iff_not_ge]

def typeICoeff (U V : ℕ) := cutoff U (μ : ArithmeticFunction ℝ)*cutoff V Λ
def typeIICoeff (U : ℕ) := remainder U (μ : ArithmeticFunction ℝ)*(ζ : ArithmeticFunction ℝ)

/-- Vaughan's identity with two independent cutoffs, in the ring of
real arithmetic functions with Dirichlet convolution. -/
theorem vaughan_identity (U V : ℕ) :
    Λ = cutoff V Λ + cutoff U (μ : ArithmeticFunction ℝ)*ArithmeticFunction.log -
      typeICoeff U V*(ζ : ArithmeticFunction ℝ) + typeIICoeff U*remainder V Λ := by
  let m := (μ : ArithmeticFunction ℝ)
  let z := (ζ : ArithmeticFunction ℝ)
  have hz : m*z = 1 := coe_moebius_mul_coe_zeta
  have hl : ArithmeticFunction.log = z*Λ := zeta_mul_vonMangoldt.symm
  unfold typeICoeff typeIICoeff remainder
  rw [hl]
  change Λ = cutoff V Λ + cutoff U m*(z*Λ) - cutoff U m*cutoff V Λ*z + ((m-cutoff U m)*z)*(Λ-cutoff V Λ)
  rw [sub_mul,hz,sub_mul,one_mul]
  ring

private theorem abs_mu (n : ℕ) : |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [intCoe_apply]; exact_mod_cast (abs_moebius_le_one (n := n))

theorem typeI_support {U V n : ℕ} (hn : U*V < n) : typeICoeff U V n = 0 := by
  rw [typeICoeff,ArithmeticFunction.mul_apply]
  apply sum_eq_zero; intro p hp
  have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
  by_cases h : p.1 ≤ U
  · have h' : ¬p.2 ≤ V := fun hh ↦ (Nat.not_le_of_lt hn) (he ▸ Nat.mul_le_mul h hh)
    simp [cutoff,h']
  · simp [cutoff,h]

theorem typeI_coeff_bound (U V n : ℕ) : |typeICoeff U V n| ≤ Real.log n := by
  rw [typeICoeff,ArithmeticFunction.mul_apply]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ t ∈ n.divisorsAntidiagonal, Λ t.2 := by
      apply sum_le_sum; intro p _
      by_cases h : p.1 ≤ U <;> by_cases h' : p.2 ≤ V
      all_goals simp only [cutoff_apply,h,h',↓reduceIte,abs_mul,abs_zero,mul_zero,zero_mul,abs_of_nonneg vonMangoldt_nonneg]
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right (abs_mu p.1) (vonMangoldt_nonneg (n := p.2))
      all_goals exact vonMangoldt_nonneg
    _ = _ := by rw [Nat.sum_divisorsAntidiagonal' (fun _ n ↦ Λ n),vonMangoldt_sum]

theorem typeII_support {U n : ℕ} (hn : n ≤ U) : typeIICoeff U n = 0 := by
  rw [typeIICoeff,coe_mul_zeta_apply]; apply sum_eq_zero
  intro d hd
  have h := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1).trans hn
  simp [remainder_apply,not_lt.mpr h]

theorem typeII_coeff_bound (U n : ℕ) : |typeIICoeff U n| ≤ n.divisors.card := by
  rw [typeIICoeff,coe_mul_zeta_apply]; apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _ ∈ n.divisors, (1:ℝ) := by
      apply sum_le_sum; intro d _
      by_cases hd : U < d
      · simp only [remainder_apply,hd,↓reduceIte]; exact abs_mu d
      · simp [remainder_apply,hd]
    _ = _ := by simp

end PrimeSum
end CommonPrime
