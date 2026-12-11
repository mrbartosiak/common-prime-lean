module

public import CommonPrime.RadicalNorm
public import CommonPrime.Geometric

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset

def radicalFrequency {s : Finset ℕ} (v : s → ℤ) := ∑ c : s, (v c:ℝ)*Real.sqrt c.val
def radicalHeight {s : Finset ℕ} (v : s → ℤ) := ∑ c : s, |(v c:ℝ)| *Real.sqrt c.val

theorem radicalHeight_nonneg {s : Finset ℕ} (v : s → ℤ) : 0 ≤ radicalHeight v :=
  sum_nonneg fun _c _ ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

theorem radicalFrequency_abs {s : Finset ℕ} (v : s → ℤ) : |radicalFrequency v| ≤ radicalHeight v := by
  apply (abs_sum_le_sum_abs ..).trans_eq
  simp [radicalHeight,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]

/-- Direct separation of every nonzero harmonic on the full integer Fourier
box. The integer j is unrestricted, hence all four residue shifts are covered. -/
theorem box_harmonic_bound (s : Finset ℕ) (hs : ∀ c ∈ s, 1 < c ∧ Squarefree c)
    (v : s → ℤ) (hv : ∃ c, v c ≠ 0) (j : ℤ) (m : ℕ) (hm : 0 < m) (l r : ℕ) :
    ‖∑ i ∈ Ico l r, osc (i*(m*(radicalFrequency v+j/4)))‖ ≤
      2*(2+8*(m:ℝ)*radicalHeight v)^(Module.finrank ℚ (radicalField s)-1) := by
  let β := (m:ℝ)*(radicalFrequency v+j/4)
  let z : ℤ := m*j-4*round β
  let w (c : s) : ℤ := 4*m*v c
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  obtain ⟨c,hc⟩ := hv
  have hw : w c ≠ 0 := by
    dsimp [w]; exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hm.ne')) hc
  have freq : radicalFrequency w = 4*m*radicalFrequency v := by
    unfold radicalFrequency w
    push_cast
    rw [mul_sum]
    apply sum_congr rfl; intros; ring
  have height : radicalHeight w = 4*m*radicalHeight v := by
    unfold radicalHeight w
    push_cast
    simp only [abs_mul,abs_of_nonneg pm.le,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    rw [mul_sum]
    apply sum_congr rfl; intros; ring
  have near : (z:ℝ)+radicalFrequency w = 4*(β-round β) := by
    dsimp only [z]; push_cast; rw [freq]; dsimp [β]; ring
  have err : |(z:ℝ)+radicalFrequency w| = 4*integerDistance β := by
    rw [near,abs_mul]; norm_num [integerDistance]
  have zmax : |(z:ℝ)| ≤ 2+4*m*radicalHeight v := by
    calc
      _ = |((z:ℝ)+radicalFrequency w)-radicalFrequency w| := by rw [add_sub_cancel_right]
      _ ≤ |(z:ℝ)+radicalFrequency w|+|radicalFrequency w| := abs_sub .. 
      _ ≤ _ := by
        rw [err]
        have hdist : integerDistance β ≤ 1/2 := abs_sub_round _
        linarith only [hdist,(radicalFrequency_abs w).trans_eq height]
  have sep := radical_norm_separation s hs w ⟨c,hw⟩ z
  change 1 ≤ |(z:ℝ)+radicalFrequency w| *(|(z:ℝ)|+radicalHeight w)^_ at sep
  rw [err] at sep
  have hb : |(z:ℝ)| + radicalHeight w ≤ 2 + 8*m*radicalHeight v := by
    rw [height]; linarith only [zmax]
  have hD := pow_le_pow_left₀ (add_nonneg (abs_nonneg _) (radicalHeight_nonneg w)) hb
    (Module.finrank ℚ (radicalField s)-1)
  have bound := sep.trans (mul_le_mul_of_nonneg_left hD (mul_nonneg (by norm_num) (abs_nonneg _)))
  have hp : 0 < integerDistance β := by
    by_contra! h
    have hz := le_antisymm h (abs_nonneg _)
    rw [hz,mul_zero,zero_mul] at bound
    norm_num at bound
  apply le_of_mul_le_mul_right _ hp
  change ‖∑ i ∈ Ico l r, osc (i*β)‖ * integerDistance β ≤ _
  nlinarith only [oscillation_distance l r β,bound]

end CommonPrime
