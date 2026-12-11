module

public import CommonPrime.BandGeometry
public import CommonPrime.MovingPrefix
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Filter Finset
open scoped Topology

def movingUpper (a Z v : ℕ) := centeredPrefix a (movingCutoff v^2) (primePhases v) -
  centeredPrefix a (lowerRadius Z^2) (primePhases v)

/-- The two upper-band terms of Appendix A.4 for the concrete moving
sum on primes congruent to three modulo four. -/
theorem movingUpper_rate (a : ℕ) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop,
    dyadicSquare Z (fun p ↦ Real.pi*movingUpper a Z p) ≤
      C*((Real.log Z)^4/(Z:ℝ)^(1/12:ℝ)+(Real.log Z)^2/(Z:ℝ)^(5/32:ℝ)) := by
  obtain ⟨C,hC,h⟩ := upperBand_prime_estimate a ha (by norm_num : (0:ℝ) < 1/8)
  let c := 2/Real.log 2+3
  let D : ℝ := 128*7^3
  let E := c*C*(2:ℝ)^(27/32:ℝ)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hD : 0 ≤ (D:ℝ) := by norm_num [D]
  have hE : 0 ≤ E := by dsimp [E]; positivity
  refine ⟨320*((D:ℝ)+E),by positivity,?_⟩
  filter_upwards [h,upperBand_parameters,lowerRadius_bounds,upperLevels_cover,eventually_ge_atTop 2]
    with Z hZ hp hb hu h₂
  let L := Real.log Z
  let B : ℝ := lowerRadius Z
  let U : ℝ := lastRadius Z
  obtain ⟨bpos,lpos,upos,powB,hlog,hU⟩ := hp
  have hz : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hL : 0 ≤ L := by change 0 ≤ Real.log Z; linarith
  have hlog0 : 0 ≤ Real.log (4*U^2) := Real.log_nonneg (by change 1 ≤ U at upos; nlinarith [sq_nonneg (U-1)])
  have hlog₂ : (2*(Nat.log 2 Z:ℝ)+3) ≤ c*L := by
    have hh := Real.natLog_le_logb Z 2
    rw [Real.logb] at hh
    change 1 ≤ L at lpos
    dsimp [c,L] at lpos ⊢; norm_num only [Nat.cast_ofNat] at hh
    simp only [div_eq_mul_inv] at hh ⊢
    nlinarith only [hh,lpos]
  have hn := hZ B (upperLevels Z) (by dsimp only [B]; exact_mod_cast hb.1) (Nat.zero_lt_succ _)
  have end_eq : (2:ℝ)^(upperLevels Z-1)*B=U := by dsimp [B,U,lastRadius]; push_cast; rfl
  dsimp only at hn; rw [end_eq] at hn
  have he (p : ℕ) (hmem : p ∈ dyadicPrimes3 Z) :
      ∑ j ∈ range (upperLevels Z), Real.pi*upperBlock a (2^j*B) p = Real.pi*movingUpper a Z p := by
    obtain ⟨hp',_⟩ := mem_dyadicPrimes3.mp hmem
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hp'
    have h₁ := (movingCutoff_mono hhi).trans hu.2.2.le
    have h₂ := hb.2.2.trans (movingCutoff_mono hlo.le)
    rw [← mul_sum,upperBand_sub_prefix,min_eq_right (Nat.pow_le_pow_left h₁ 2),min_eq_left (Nat.pow_le_pow_left h₂ 2)]
    rfl
  have same : dyadicSquare Z (fun p ↦ Real.pi*movingUpper a Z p) =
      dyadicSquare Z (fun p ↦ ∑ j ∈ range (upperLevels Z), Real.pi*upperBlock a (2^j*B) p) := by
    unfold dyadicSquare; congr 1; apply sum_congr rfl; intro p h; exact congrArg (· ^ 2) (he p h).symm
  rw [same]
  apply hn.trans
  have dpos : 0 < (Z:ℝ)^(1/12:ℝ) := Real.rpow_pos_of_pos hz _
  have boundD : 64*(1+Real.log (4*U^2))^3/B ≤ (D:ℝ)*L^3/(Z:ℝ)^(1/12:ℝ) := by
    apply (div_le_div_iff₀ bpos dpos).mpr
    change _ ≤ (128*7^3:ℝ)*L^3*B
    have hh := mul_le_mul (pow_le_pow_left₀ (by linarith) hlog 3) powB dpos.le (by positivity)
    dsimp only [L,B,U] at *
    nlinarith only [hh]
  have hpw : (Z:ℝ)^(27/32:ℝ)/Z = 1/(Z:ℝ)^(5/32:ℝ) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    rw [← Real.rpow_add hz]; norm_num
  have boundE : (2*(Nat.log 2 Z:ℝ)+3)*(C*U^(1+(1/8:ℝ)))/Z ≤ E*L/(Z:ℝ)^(5/32:ℝ) := by
    calc
      _ ≤ (c*L)*(C*((2:ℝ)^(27/32:ℝ)*(Z:ℝ)^(27/32:ℝ)))/Z := by gcongr
      _ = E*L*((Z:ℝ)^(27/32:ℝ)/Z) := by dsimp [E]; ring
      _ = _ := by rw [hpw]; ring
  change 32*(10*L*_+10*L*_) ≤ _
  apply (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left boundD (by positivity : 0 ≤ 10*L))
    (mul_le_mul_of_nonneg_left boundE (by positivity : 0 ≤ 10*L))) (by norm_num : (0:ℝ) ≤ 32)).trans
  change _ ≤ 320*((D:ℝ)+E)*(L^4/_+L^2/_)
  simp only [div_eq_mul_inv]
  nlinarith only [mul_nonneg hD (show 0 ≤ L^2*((Z:ℝ)^(5/32:ℝ))⁻¹ by positivity),
    mul_nonneg hE (show 0 ≤ L^4*((Z:ℝ)^(1/12:ℝ))⁻¹ by positivity)]

theorem movingUpper_tendsto (a : ℕ) (ha : 0 < a) :
    Tendsto (fun Z ↦ dyadicSquare Z (fun p ↦ Real.pi*movingUpper a Z p)) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := movingUpper_rate a ha
  have decay (j : ℕ) {e : ℝ} (he : 0 < e) :
      Tendsto (fun Z : ℕ ↦ Real.log Z^j/(Z:ℝ)^e) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.rpow_natCast] using
      ((isLittleO_log_rpow_rpow_atTop (j:ℝ) he).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hh := ((decay 4 (by norm_num : (0:ℝ) < 1/12)).add (decay 2 (by norm_num : (0:ℝ) < 5/32))).const_mul C
  simp only [add_zero,mul_zero] at hh
  exact squeeze_zero' (Eventually.of_forall fun Z ↦ by unfold dyadicSquare; positivity) h hh

end CommonPrime
