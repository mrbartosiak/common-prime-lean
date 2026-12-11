module

public import CommonPrime.ChordRemainder
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Set intervalIntegral

def chordSlope (s : ℝ) := (1-s)/Real.sqrt (s*(2-s))
def chordIntegral (t : ℝ) := 4*∫ s in (0:ℝ)..1, Real.sqrt (s*(2-s))*Real.cos (t*(1-s))

theorem chordRem_integrable : IntervalIntegrable chordRem volume 0 1 :=
  MonotoneOn.intervalIntegrable (by simpa using chordRem_increasing)

theorem chordSlope_integrable : IntervalIntegrable chordSlope volume 0 1 := by
  have hh := (intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num : (-1:ℝ)< -(1/2:ℝ))).const_mul (Real.sqrt 2)⁻¹
  apply (hh.sub chordRem_integrable).congr_uIoo
  intro x hx
  rw [uIoo_of_lt (by norm_num : (0:ℝ)<1)] at hx
  change _ - chordRem x = chordSlope x
  rw [chordSlope,chordRem_split hx.1 hx.2.le,mul_inv_rev,Real.sqrt_eq_rpow (x := x),Real.rpow_neg hx.1.le]
  ring

/-- Integration by parts at both endpoints of the disk chord. The singular
derivative is integrable up to the boundary. -/
theorem chordIntegral_parts (t : ℝ) : t*chordIntegral t =
    4*∫ s in (0:ℝ)..1, chordSlope s*Real.sin (t*(1-s)) := by
  let u := fun s : ℝ ↦ Real.sqrt (s*(2-s))
  let v := fun s : ℝ ↦ Real.sin (t*(1-s))
  let v' := fun s : ℝ ↦ (-t)*Real.cos (t*(1-s))
  have hu : ∀ x ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1), HasDerivAt u (chordSlope x) x := by
    intro x hx
    have hx' : x ∈ Ioo (0:ℝ) 1 := by simpa using hx
    have hp : 0 < x*(2-x) := mul_pos hx'.1 (by linarith [hx'.2])
    have hd := ((hasDerivAt_id x).mul ((hasDerivAt_const x (2:ℝ)).sub (hasDerivAt_id x))).sqrt hp.ne'
    change HasDerivAt (fun s : ℝ ↦ Real.sqrt (s*(2-s))) ((1-x)/Real.sqrt (x*(2-x))) x
    change HasDerivAt (fun s : ℝ ↦ Real.sqrt (s*(2-s))) ((1*(2-x)+x*(0-1))/(2*Real.sqrt (x*(2-x)))) x at hd
    convert hd using 1; ring
  have hv : ∀ x ∈ Ioo (min (0:ℝ) 1) (max (0:ℝ) 1), HasDerivAt v (v' x) x := by
    intro x _
    have hd := (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul t).sin
    change HasDerivAt (fun s : ℝ ↦ Real.sin (t*(1-s))) (-t*Real.cos (t*(1-x))) x
    change HasDerivAt (fun s : ℝ ↦ Real.sin (t*(1-s))) (Real.cos (t*(1-x))*(t*(0-1))) x at hd
    convert hd using 1; ring
  have he := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (show ContinuousOn u _ by unfold u; fun_prop) (show ContinuousOn v _ by unfold v; fun_prop)
    hu hv chordSlope_integrable ((show Continuous v' by unfold v'; fun_prop).intervalIntegrable 0 1)
  have heq : (fun s ↦ u s*v' s) = fun s ↦ -t*(u s*Real.cos (t*(1-s))) := by
    funext s; dsimp [v']; ring
  rw [heq,intervalIntegral.integral_const_mul] at he
  simp only [u,v,sub_self,mul_zero,Real.sin_zero,mul_zero,zero_mul,Real.sqrt_zero,zero_sub,sub_zero] at he
  unfold chordIntegral
  linarith only [he]

end CommonPrime
