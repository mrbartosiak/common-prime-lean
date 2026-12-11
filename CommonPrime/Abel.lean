module

public import CommonPrime.Geometric
public import Mathlib.Algebra.BigOperators.Module

@[expose] public section
noncomputable section
namespace CommonPrime
namespace PrimeSum
open Finset

/-- Abel summation on a fixed prefix, retaining the exact total variation
needed for log weights and for their reciprocals. -/
theorem abel_bound (f : ℕ → ℝ) (g : ℕ → ℂ) (N : ℕ) {A : ℝ} (_hA : 0 ≤ A)
    (h : ∀ k ≤ N, ‖∑ i ∈ range k, g i‖ ≤ A) :
    ‖∑ i ∈ range N, f i • g i‖ ≤
      (|f (N-1)| + ∑ i ∈ range (N-1), |f (i+1)-f i|)*A := by
  rw [sum_range_by_parts]
  apply (norm_sub_le ..).trans
  rw [norm_smul,Real.norm_eq_abs,add_mul,sum_mul]
  apply add_le_add (mul_le_mul_of_nonneg_left (h N le_rfl) (abs_nonneg _))
  apply (norm_sum_le ..).trans
  apply sum_le_sum; intro i hi
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h (i+1) (by have := mem_range.mp hi; omega)) (abs_nonneg _)

/-- Increasing nonnegative weights. -/
theorem abel_monotone (f : ℕ → ℝ) (g : ℕ → ℂ) (N : ℕ) (hf : Monotone f) (h₀ : 0 ≤ f 0)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ k ≤ N, ‖∑ i ∈ range k, g i‖ ≤ A) :
    ‖∑ i ∈ range N, f i • g i‖ ≤ 2*f (N-1)*A := by
  apply (abel_bound f g N hA h).trans
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (hf (Nat.le_succ _)))]
  rw [sum_range_sub f,abs_of_nonneg (h₀.trans (hf (Nat.zero_le _)))]
  apply mul_le_mul_of_nonneg_right _ hA; linarith

/-- Decreasing nonnegative weights, used to remove the von Mangoldt log. -/
theorem abel_antitone (f : ℕ → ℝ) (g : ℕ → ℂ) (N : ℕ) (hf : Antitone f) (h₀ : ∀ i, 0 ≤ f i)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ k ≤ N, ‖∑ i ∈ range k, g i‖ ≤ A) :
    ‖∑ i ∈ range N, f i • g i‖ ≤ f 0*A := by
  apply (abel_bound f g N hA h).trans_eq
  simp_rw [abs_of_nonpos (sub_nonpos.mpr (hf (Nat.le_succ _)))]
  rw [sum_neg_distrib,sum_range_sub f,abs_of_nonneg (h₀ _)]; ring

/-- A log-weighted linear exponential sum in Type I. -/
theorem log_harmonic_bound (θ : ℝ) (N : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ l r : ℕ, ‖∑ i ∈ Ico l r, osc (i*θ)‖ ≤ A) :
    ‖∑ i ∈ Ioc 0 N, ((Real.log i:ℝ):ℂ)*osc (i*θ)‖ ≤ 2*Real.log (N+1)*A := by
  let f (i : ℕ) := Real.log ((i+1:ℕ):ℝ)
  let g (i : ℕ) := osc (((i+1:ℕ):ℝ)*θ)
  have he (k : ℕ) (F : ℕ → ℂ) : ∑ i ∈ Ioc 0 k, F i = ∑ i ∈ range k, F (i+1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_Ioc_succ_top (Nat.zero_le k),sum_range_succ,ih]
  rw [he]
  change ‖∑ i ∈ range N, f i • g i‖ ≤ _
  have hf : Monotone f := by
    intro i j hij; apply Real.log_le_log (by positivity); exact_mod_cast Nat.add_le_add_right hij 1
  apply (abel_monotone f g N hf (by simp [f]) hA ?_).trans
  · apply mul_le_mul_of_nonneg_right _ hA; gcongr; simpa only [f,Nat.cast_add_one] using (hf (Nat.sub_le N 1))
  · intro k _
    rw [← he k (fun i ↦ osc (i*θ))]
    simpa only [← Finset.Ico_add_one_add_one_eq_Ioc,Nat.zero_add] using h 1 (k+1)

end PrimeSum
end CommonPrime
