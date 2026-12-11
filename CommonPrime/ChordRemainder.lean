module

public import CommonPrime.DiskEndpoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Complex MeasureTheory Set intervalIntegral

/-- Bounded increasing remainder after removing the endpoint singularity
from the derivative of the positive disk chord. -/
def chordRem (s : ℝ) :=
  Real.sqrt s/2*((Real.sqrt (2-s))⁻¹+(Real.sqrt (2-s)+Real.sqrt 2)⁻¹)

theorem chordRem_split {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) :
    (1-s)/Real.sqrt (s*(2-s)) = (Real.sqrt 2*Real.sqrt s)⁻¹-chordRem s := by
  let a := Real.sqrt s
  let r := Real.sqrt (2-s)
  let c := Real.sqrt 2
  have ha : 0 < a := Real.sqrt_pos.mpr hs
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hh : 0 < r+c := by positivity
  have ha' : a^2=s := Real.sq_sqrt hs.le
  have hr' : r^2=2-s := Real.sq_sqrt (by linarith)
  have hc' : c^2=2 := Real.sq_sqrt (by norm_num)
  rw [Real.sqrt_mul hs.le]
  change (1-s)/(a*r)=(c*a)⁻¹-a/2*(r⁻¹+(r+c)⁻¹)
  field_simp
  grobner

theorem chordRem_increasing : MonotoneOn chordRem (Icc 0 1) := by
  intro x hx y hy hxy
  unfold chordRem
  apply mul_le_mul
  · gcongr
  · have hpos : 0 < Real.sqrt (2-y) := Real.sqrt_pos.mpr (by linarith [hy.2])
    have hle : Real.sqrt (2-y) ≤ Real.sqrt (2-x) := Real.sqrt_le_sqrt (by linarith)
    exact add_le_add (inv_anti₀ hpos hle) (inv_anti₀ (by positivity) (add_le_add hle le_rfl))
  · positivity
  · positivity

def eAngular (t x : ℝ) := Complex.exp ((Complex.I*(t:ℂ))*(x:ℂ))

theorem eAngular_norm (t x : ℝ) : ‖eAngular t x‖=1 := by simp [eAngular,Complex.norm_exp]

theorem eAngular_interval (a b t : ℝ) (ht : t ≠ 0) :
    ‖∫ x in a..b, eAngular t x‖ ≤ 2/|t| := by
  unfold eAngular
  rw [integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ht)),norm_div,norm_mul,
    Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  exact (norm_sub_le ..).trans_eq (by change ‖eAngular t b‖+‖eAngular t a‖=2; rw [eAngular_norm,eAngular_norm]; norm_num)

/-- A single inverse power of the angular frequency suffices for the
remainder in the chord derivative. The next integration contributes another. -/
theorem chordRem_fourier_bound (t : ℝ) (ht : t ≠ 0) :
    ‖∫ s in (0:ℝ)..1, chordRem s • eAngular t s‖ ≤ chordRem 1*(2/|t|) := by
  have hc : Continuous (eAngular t) := by unfold eAngular; fun_prop
  obtain ⟨x,_,hx⟩ := exists_le_const_mul_norm_intervalIntegral_of_nonneg_of_monotoneOn
    (by norm_num : (0:ℝ)≤1) (show 0 ≤ chordRem 0 by simp [chordRem]) chordRem_increasing
    (hc.intervalIntegrable (μ := volume) 0 1)
  exact hx.trans (mul_le_mul_of_nonneg_left (eAngular_interval _ _ _ ht) (by unfold chordRem; positivity))

end CommonPrime
