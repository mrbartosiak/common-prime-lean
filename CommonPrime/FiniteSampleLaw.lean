module

public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset
open scoped ENNReal Classical

theorem finiteSample_prob {P : Finset ℕ} (hP : P.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset P) where
  measure_univ := by
    rw [Measure.uniformOfFinset_apply]
    have h : (P.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
    simpa using ENNReal.div_self h (by finiteness)

theorem finiteSample_integrable {E : Type} [NormedAddCommGroup E] (f : ℕ → E)
    {P : Finset ℕ} (hP : P.Nonempty) : Integrable f (Measure.uniformOfFinset P) := by
  have h : (P.card:ℝ≥0∞) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
  exact integrable_finsetSum_measure.mpr (fun _ _ ↦
    (integrable_dirac (by finiteness)).smul_measure (ENNReal.inv_ne_top.mpr h))

theorem integral_finiteSample {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℕ → E) {P : Finset ℕ} (hP : P.Nonempty) :
    ∫ p, f p ∂(Measure.uniformOfFinset P) = (P.card:ℝ)⁻¹ • ∑ p ∈ P, f p := by
  have h := integrable_finsetSum_measure.mp (finiteSample_integrable f hP)
  rw [Measure.uniformOfFinset,integral_finsetSum_measure h]
  simp [Finset.smul_sum]

theorem finiteSample_real {P : Finset ℕ} (S : Set ℕ) :
    (Measure.uniformOfFinset P).real S = ((P.filter (· ∈ S)).card:ℝ)/P.card := by
  classical
  simp [measureReal_def,Measure.uniformOfFinset_apply,ENNReal.toReal_div]

end CommonPrime
