module

public import CommonPrime.ShiftedCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Filter
open scoped Topology

/-- At integral squared radius, translating the lattice by at most R^(-2/3)
changes the normalized sharp disk error by O(X^(-1/24)), uniformly in
the translation. Here R = sqrt X. -/
theorem small_translation_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ u v : ℝ,
    u^2+v^2 ≤ ((X:ℝ)^(-(1/3:ℝ)))^2 →
      |(shiftedCount X u v:ℝ)-closedCount X|/(X:ℝ)^(1/4:ℝ) ≤ C/(X:ℝ)^(1/24:ℝ) := by
  obtain ⟨C,hC,h⟩ := annulus_shell_bound (by norm_num : (0:ℝ)<1/24)
  refine ⟨9*C*(2:ℝ)^(1/24:ℝ),by positivity,?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/24)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 2,eventually_ge_atTop 1] with X ht hX
  intro u v huv
  let t := (X:ℝ)^(1/24:ℝ)
  let ρ := (X:ℝ)^(-(1/3:ℝ))
  let w := ⌈2*Real.sqrt X*ρ+ρ^2⌉₊
  change 2 ≤ t at ht
  have hp : (0:ℝ) < X := by exact_mod_cast hX
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hpow (k : ℕ) : t^k = (X:ℝ)^((1/24:ℝ)*k) := (Real.rpow_mul_natCast hp.le ..).symm
  have h24 : t^24=(X:ℝ) := by rw [hpow]; norm_num
  have h6 : t^6=(X:ℝ)^(1/4:ℝ) := by rw [hpow]; norm_num
  have h12 : t^12=Real.sqrt X := by rw [hpow,Real.sqrt_eq_rpow]; norm_num
  have hr : ρ = 1/t^8 := by dsimp [ρ]; rw [hpow,Real.rpow_neg hp.le]; norm_num [one_div]
  have hr0 : 0 ≤ ρ := by rw [hr]; positivity
  have hr1 : ρ ≤ 1 := by rw [hr]; apply (div_le_one (by positivity)).mpr; exact one_le_pow₀ ht1
  have hr2 : 2*Real.sqrt X*ρ=2*t^4 := by rw [← h12,hr]; field_simp
  have hw : (w:ℝ) ≤ 4*t^4 := by
    have hh : (w:ℝ) < (2*Real.sqrt X*ρ+ρ^2)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [hr2] at hh
    nlinarith only [hh,pow_le_pow_left₀ hr0 hr1 2,one_le_pow₀ ht1 (n := 4)]
  have hwX : w < X := by
    have h20 : 4 < t^20 := (by norm_num : (4:ℝ)<2^20).trans_le (pow_le_pow_left₀ (by norm_num) ht 20)
    have hh := mul_lt_mul_of_pos_left h20 (pow_pos ht0 4)
    apply (Nat.cast_lt (α := ℝ)).mp; rw [← h24]; nlinarith only [hw,hh]
  have hcount := shiftedCount_error (X := X) hr0 huv hwX
  have hh := h X w hwX
  have hlog : ((X+w:ℕ):ℝ)^(1/24:ℝ) ≤ (2:ℝ)^(1/24:ℝ)*t := by
    rw [← Real.mul_rpow (by norm_num) hp.le]
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    push_cast; linarith only [(by exact_mod_cast hwX : (w:ℝ)<X)]
  have hw' : 2*(w:ℝ)+1 ≤ 9*t^4 := by linarith only [hw,one_le_pow₀ ht1 (n := 4)]
  rw [← h6]; change _ ≤ _/t
  apply (div_le_div_iff₀ (by positivity) ht0).mpr
  calc
    _ ≤ (C*(2*(w:ℝ)+1)*((X+w:ℕ):ℝ)^(1/24:ℝ))*t := mul_le_mul_of_nonneg_right (hcount.trans hh) ht0.le
    _ ≤ (C*(9*t^4)*((2:ℝ)^(1/24:ℝ)*t))*t := by gcongr
    _ = _ := by ring

end CommonPrime
