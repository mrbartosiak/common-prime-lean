module

public import CommonPrime.RootApproximation

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset Census

/-- Uniform interval bound for every nonzero harmonic used in a Type I sum
or in a differenced Type II sum. j/4 includes all residue-class projectors. -/
theorem low_frequency_harmonic {a m n : ℕ} (ha : 0 < a) {B : ℝ} (hB : 1 ≤ B)
    (hm : Real.sqrt m ≤ B) (hn : Real.sqrt n ≤ B) (hi : ¬IsSquare (a*m))
    {α : ℝ} (hα : α = lambda a m + lambda a n ∨ (m ≠ n ∧ α = lambda a m - lambda a n))
    (j : ℤ) {k : ℕ} (hk : 0 < k) (l r : ℕ) :
    ‖∑ v ∈ Ico l r, osc (v*(k*(α+j/4)))‖ ≤ 128*((1+4*Real.sqrt a)*B)^3*(k:ℝ)^3 := by
  let β := (k:ℝ)*(α+j/4)
  let t := round β
  let h : ℤ := 4*t-(k:ℤ)*j
  let q := 4*k
  let A := (1+4*Real.sqrt a)*B
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have hp' : (0:ℝ) < q := by dsimp [q]; positivity
  have he : |(h:ℝ)/q-α| = integerDistance β/k := by
    have hh : (h:ℝ)/q-α = -((β-(t:ℝ))/k) := by
      dsimp [h,q,β]; push_cast; field_simp; ring
    rw [hh,abs_neg,abs_div,abs_of_pos hp]; rfl
  have hnear : |(h:ℝ)/q-α| ≤ 1 := by
    rw [he,div_le_one hp]
    exact (abs_sub_round β).trans ((by norm_num : (1/2:ℝ) ≤ 1).trans (by exact_mod_cast hk : (1:ℝ) ≤ k))
  have hlow := low_frequency_separation ha hB hm hn hi hα h (q := q) (by omega) hnear
  rw [he] at hlow
  have hb : 1 ≤ 256*(k:ℝ)^3*A^3*integerDistance β := by
    change 1 ≤ (q:ℝ)^4*A^3*(integerDistance β/k) at hlow
    apply hlow.trans_eq
    dsimp [q]; push_cast; field_simp; ring
  have hgeom := oscillation_distance l r β
  have hdist : 0 < integerDistance β := by
    by_contra! hle
    have hz : integerDistance β = 0 := le_antisymm hle (abs_nonneg _)
    rw [hz,mul_zero] at hb; linarith
  apply le_of_mul_le_mul_right _ hdist
  change _ ≤ 128*A^3*(k:ℝ)^3*integerDistance β
  nlinarith only [hgeom,hb]

end CommonPrime
