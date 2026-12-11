module

public import CommonPrime.Boundary
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset
open scoped Real

def osc (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*(2*Real.pi*Complex.I))
def integerDistance (x : ℝ) := |x-(round x:ℝ)|

theorem osc_norm (x : ℝ) : ‖osc x‖ = 1 := by simp [osc,Complex.norm_exp]
theorem osc_add (x y : ℝ) : osc (x+y) = osc x * osc y := by
  simp only [osc,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem osc_neg (x : ℝ) : osc (-x) = star (osc x) := by
  change Complex.exp _ = (starRingEnd ℂ) (Complex.exp _)
  rw [← Complex.exp_conj]; congr 1; push_cast; simp [map_ofNat]
theorem osc_nat_mul (v : ℕ) (x : ℝ) : osc (v*x) = osc x^v := by
  induction v with
  | zero => simp [osc]
  | succ v ih => rw [Nat.cast_add_one,add_one_mul,osc_add,ih,pow_succ]
theorem osc_int (j : ℤ) : osc j = 1 := by simp [osc]

theorem osc_chord (x : ℝ) : 4*integerDistance x ≤ ‖osc x-1‖ := by
  let y := x-(round x:ℝ)
  have he : osc x = osc y := by
    calc
      _ = osc (y+(round x:ℝ)) := by dsimp [y]; rw [sub_add_cancel]
      _ = _ := by rw [osc_add,osc_int,mul_one]
  rw [he]
  have harg : osc y = Complex.exp (Complex.I*((2*Real.pi*y:ℝ):ℂ)) := by
    unfold osc; push_cast; congr 1; ring
  rw [harg,Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [show 2*Real.pi*y/2 = Real.pi*y by ring,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hs := Real.mul_abs_le_abs_sin (x := Real.pi*y) (by
    rw [abs_mul,abs_of_pos Real.pi_pos]; nlinarith only [mul_le_mul_of_nonneg_left (abs_sub_round x) Real.pi_pos.le])
  rw [abs_mul,abs_of_pos Real.pi_pos] at hs
  have hh : 2/Real.pi*(Real.pi*|y|) = 2*|y| := by field_simp
  rw [hh] at hs
  change 4*|y| ≤ _
  linarith

/-- Reciprocal-distance bound for a geometric sum on any integer interval.
The multiplied form also covers an integral frequency and an empty interval. -/
theorem oscillation_distance (l r : ℕ) (x : ℝ) :
    ‖∑ v ∈ Ico l r, osc (v*x)‖ * integerDistance x ≤ 1/2 := by
  have hd : 0 ≤ integerDistance x := abs_nonneg _
  by_cases h : osc x = 1
  · have hh := osc_chord x; rw [h,sub_self,norm_zero] at hh
    rw [show integerDistance x = 0 by linarith,mul_zero]; norm_num
  by_cases h' : l ≤ r
  · simp_rw [osc_nat_mul]
    rw [geom_sum_Ico h h',norm_div]
    have hn : ‖osc x^r-osc x^l‖ ≤ 2 := by
      simpa only [norm_pow,osc_norm,one_pow,one_add_one_eq_two] using norm_sub_le (osc x^r) (osc x^l)
    have hpos := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    rw [div_mul_eq_mul_div,div_le_iff₀ hpos]
    nlinarith only [mul_le_mul_of_nonneg_right hn hd,osc_chord x]
  · simp [Ico_eq_empty_of_le (by omega : r ≤ l)]

def clip (m n Z : ℕ) := (Ioc Z (2*Z)).filter (fun v ↦ m ≤ movingCutoff v^2 ∧ n ≤ movingCutoff v^2)

theorem clip_interval (m n Z : ℕ) : ∃ l, clip m n Z = Ico l (2*Z+1) := by
  obtain ⟨l,hl⟩ := movingCutoff_interval m n Z
  refine ⟨l,?_⟩
  ext v
  have h := Set.ext_iff.mp hl v
  simpa only [clip,mem_filter,mem_Ioc,Set.mem_ofPred_eq,Set.mem_Icc,mem_Ico,
    Nat.lt_succ_iff,and_assoc] using h

def clippedKernel (m n Z : ℕ) (x : ℝ) := ‖∑ v ∈ clip m n Z, osc (v*x)‖

theorem clippedKernel_bounds (m n Z : ℕ) (x : ℝ) :
    0 ≤ clippedKernel m n Z x ∧ clippedKernel m n Z x ≤ Z ∧
    clippedKernel m n Z x * integerDistance x ≤ 1/2 := by
  refine ⟨norm_nonneg _,?_,?_⟩
  · calc
      _ ≤ ∑ v ∈ clip m n Z, ‖osc (v*x)‖ := norm_sum_le _ _
      _ = (clip m n Z).card := by simp [osc_norm]
      _ ≤ (Z:ℝ) := by
        have h := card_le_card (filter_subset (fun v ↦ m ≤ movingCutoff v^2 ∧ n ≤ movingCutoff v^2) (Ioc Z (2*Z)))
        rw [Nat.card_Ioc] at h; exact_mod_cast (show (clip m n Z).card ≤ Z by dsimp [clip]; omega)
  · obtain ⟨l,hl⟩ := clip_interval m n Z
    simpa [clippedKernel,hl] using oscillation_distance l (2*Z+1) x

end CommonPrime
