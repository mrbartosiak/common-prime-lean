module

public import CommonPrime.UpperBlock
public import CommonPrime.PrimeBlocks
public import Mathlib.Algebra.Order.Field.GeomSum

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset Filter
open scoped Real

def dyadicSquare (Z : ℕ) (f : ℕ → ℝ) :=
  (∑ p ∈ dyadicPrimes3 Z, f p^2)/(dyadicPrimes3 Z).card

private def vector (Z : ℕ) (f : ℕ → ℝ) : EuclideanSpace ℝ (dyadicPrimes3 Z) :=
  (Real.sqrt ((dyadicPrimes3 Z).card:ℝ))⁻¹ • WithLp.toLp 2 (fun p ↦ f p.val)

private theorem vector_sq (Z : ℕ) (f : ℕ → ℝ) : ‖vector Z f‖^2 = dyadicSquare Z f := by
  rw [vector,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq]
  change _*(∑ p : dyadicPrimes3 Z, (f p.val)^2) = _
  rw [sum_coe_sort (dyadicPrimes3 Z) (fun p ↦ f p^2)]; simp [dyadicSquare,div_eq_inv_mul]

/-- Minkowski summation of a decreasing and an increasing geometric bound.
The constant is uniform in the number of blocks and in the prime sample. -/
theorem sum_dyadic_squares (Z J : ℕ) (f : ℕ → ℕ → ℝ) {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (h : ∀ j < J, dyadicSquare Z (f j) ≤ D*(1/2:ℝ)^j+E*(1/2:ℝ)^(J-1-j)) :
    dyadicSquare Z (fun p ↦ ∑ j ∈ range J, f j p) ≤ 32*(D+E) := by
  let r : ℝ := 3/4
  have hr : 0 ≤ r := by norm_num [r]
  have major (X : ℝ) (hX : 0 ≤ X) (k : ℕ) : X*(1/2:ℝ)^k ≤ (Real.sqrt X*r^k)^2 := by
    rw [mul_pow,Real.sq_sqrt hX,← pow_mul,pow_mul',sq]
    apply mul_le_mul_of_nonneg_left _ hX
    exact pow_le_pow_left₀ (by norm_num) (by norm_num [r]) k
  have single (j : ℕ) (hj : j < J) :
      ‖vector Z (f j)‖ ≤ Real.sqrt D*r^j+Real.sqrt E*r^(J-1-j) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [vector_sq]
    have hh := (h j hj).trans (add_le_add (major D hD j) (major E hE (J-1-j)))
    nlinarith only [hh,mul_nonneg (show 0 ≤ Real.sqrt D*r^j by positivity)
      (show 0 ≤ Real.sqrt E*r^(J-1-j) by positivity)]
  have geom : ∑ j ∈ range J, r^j ≤ 4 := by
    rw [range_eq_Ico]; convert geom_sum_Ico_le_of_lt_one (m := 0) (n := J) hr (by norm_num [r]) using 1
    norm_num [r]
  have reflected : ∑ j ∈ range J, r^(J-1-j) = ∑ j ∈ range J, r^j := sum_range_reflect _ _
  have hv : vector Z (fun p ↦ ∑ j ∈ range J, f j p) = ∑ j ∈ range J, vector Z (f j) := by
    unfold vector; rw [← smul_sum]; congr 1; ext p
    simp
  have H : ‖vector Z (fun p ↦ ∑ j ∈ range J, f j p)‖ ≤ 4*(Real.sqrt D+Real.sqrt E) := by
    rw [hv]
    calc
      _ ≤ ∑ j ∈ range J, ‖vector Z (f j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ range J, (Real.sqrt D*r^j+Real.sqrt E*r^(J-1-j)) := sum_le_sum fun j hj ↦ single j (mem_range.mp hj)
      _ = (Real.sqrt D+Real.sqrt E)*∑ j ∈ range J, r^j := by rw [sum_add_distrib,← mul_sum,← mul_sum,reflected,add_mul]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left geom (show 0 ≤ Real.sqrt D+Real.sqrt E by positivity)]
  rw [← vector_sq]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) H 2
  nlinarith only [hsq,Real.sq_sqrt hD,Real.sq_sqrt hE,sq_nonneg (Real.sqrt D-Real.sqrt E)]

end CommonPrime
