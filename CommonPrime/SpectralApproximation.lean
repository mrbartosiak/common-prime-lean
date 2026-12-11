module

public import CommonPrime.SmoothSpectrum
public import CommonPrime.SpectralShells

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset Census

local instance (n : ℕ) : Fintype (Rep n) := Fintype.ofFinite _

def taperFull (c : ℕ → ℝ) (a H p : ℕ) :=
  ∑ n ∈ Ioc 0 H, c n*weight n*Real.cos (2*Real.pi*p*lambda a n-3*Real.pi/4)

theorem diskRadius (a p : ℕ) : Real.sqrt ((a*p^2:ℕ):ℝ)=p*Real.sqrt a := by
  push_cast; rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]; ring

private theorem inv_three_quarters {x : ℝ} (hx : 0<x) :
    (Real.sqrt x*Real.sqrt (Real.sqrt x))⁻¹ = x^(-(3/4:ℝ)) := by
  simp only [Real.sqrt_eq_rpow,← Real.rpow_mul hx.le,← Real.rpow_add hx,Real.rpow_neg hx.le]
  norm_num

/-- Uniform error after summing the exact disk coefficients over every
signed lattice shell, including the zero coefficient as the area. -/
theorem smooth_spectral_error : ∃ C : ℝ, 0 ≤ C ∧ ∀ a p L Q : ℕ, 0<a → 0<p → 0<L → 2*L^2 ≤ Q →
    let R := (p:ℝ)*Real.sqrt a
    |smoothDiskCount (a*p^2) L-Real.pi*R^2-Real.sqrt R*taperFull (radialFejer L) a Q p| ≤
      C*(∑ n ∈ Icc 1 Q, (r₂ n:ℝ)/n) := by
  obtain ⟨C,hC,h⟩ := disk_coefficient_remainder
  refine ⟨C,hC,?_⟩
  intro a p L Q ha hp hL hQ R
  let f (z : ℤ × ℤ) := diskCosCoeff R z.1 z.2
  let lead (n : ℕ) := Real.sqrt R/(Real.pi*Real.sqrt n*Real.sqrt (Real.sqrt n))*
    Real.cos (2*Real.pi*p*lambda a n-3*Real.pi/4)
  have hr : 0<R := mul_pos (Nat.cast_pos.mpr hp) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha))
  have entry (n : ℕ) (hn : 0<n) (z : Rep n) : |f z.val-lead n| ≤ C/n := by
    have hs : (z.val.1:ℝ)^2+(z.val.2:ℝ)^2=n := by exact_mod_cast z.property
    have he := h hr (z.val.1:ℝ) (z.val.2:ℝ)
    rw [hs] at he
    have ht := he (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    rw [Real.sq_sqrt (Nat.cast_nonneg _)] at ht
    dsimp [lead,f]
    rw [show 2*Real.pi*p*lambda a n=2*Real.pi*Real.sqrt n*R by
      unfold lambda R; rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring]
    exact ht
  have main (n : ℕ) (hn : 0<n) :
      ∑ z : Rep n, planeFactor L z.val*lead n =
      Real.sqrt R*(radialFejer L n*weight n*Real.cos (2*Real.pi*p*lambda a n-3*Real.pi/4)) := by
    dsimp only [lead]
    rw [← sum_mul,radialFejer_sum,weight,← inv_three_quarters (Nat.cast_pos.mpr hn)]
    ring
  have err (n : ℕ) (hn : 0<n) :
      |(∑ z : Rep n, planeFactor L z.val*f z.val)-(∑ z : Rep n, planeFactor L z.val*lead n)| ≤ C*((r₂ n:ℝ)/n) := by
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ _ : Rep n, C/n := by
        apply sum_le_sum; intro z _
        rw [← mul_sub,abs_mul,abs_of_nonneg (planeFactor_bounds L z.val).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) (planeFactor_bounds L z.val).2).trans (entry n hn z)
      _ = _ := by simp [r₂,Nat.card_eq_fintype_card]; ring
  rw [smoothDisk_spectrum,diskRadius]
  change |(∑ z ∈ frequencies L ×ˢ frequencies L, planeFactor L z*f z)-Real.pi*R^2-_| ≤ _
  rw [sum_spectral_shells_pos hL hQ,show f (0,0)=Real.pi*R^2 by simpa [f] using diskCosCoeff_zero hr.le,add_sub_cancel_left,taperFull,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  rw [mul_sum]
  have hs : Icc 1 Q=Ioc 0 Q := by ext n; simp; omega
  rw [hs]
  apply sum_le_sum; intro n hn
  rw [← main n (mem_Ioc.mp hn).1]; exact err n (mem_Ioc.mp hn).1

end CommonPrime
