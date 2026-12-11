module

public import CommonPrime.Truncation
public import CommonPrime.UpperBand

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset Filter
open scoped Topology

def lowerRadius (Z : ℕ) := ⌊(Z:ℝ)^(1/12:ℝ)⌋₊
def upperLevels (Z : ℕ) := Nat.log 2 (movingCutoff (2*Z)/lowerRadius Z)+1
def lastRadius (Z : ℕ) := 2^(upperLevels Z-1)*lowerRadius Z

theorem lowerRadius_bounds : ∀ᶠ Z : ℕ in atTop,
    1 ≤ lowerRadius Z ∧ (Z:ℝ)^(1/12:ℝ)/2 ≤ lowerRadius Z ∧
      lowerRadius Z ≤ movingCutoff Z := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/12)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 2,eventually_ge_atTop 1] with Z hZ h₁
  change 2 ≤ (Z:ℝ)^(1/12:ℝ) at hZ
  have hl : 1 ≤ lowerRadius Z := Nat.le_floor (by norm_num; linarith)
  have hh := Nat.lt_floor_add_one ((Z:ℝ)^(1/12:ℝ))
  change _ < (lowerRadius Z:ℝ)+1 at hh
  refine ⟨hl,by linarith,?_⟩
  exact Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h₁) (by norm_num))

theorem upperLevels_cover : ∀ᶠ Z : ℕ in atTop,
    1 ≤ lastRadius Z ∧ lastRadius Z ≤ movingCutoff (2*Z) ∧
      movingCutoff (2*Z) < 2^(upperLevels Z)*lowerRadius Z := by
  filter_upwards [lowerRadius_bounds] with Z h
  let M := movingCutoff (2*Z)
  let B := lowerRadius Z
  have hB : 0 < B := h.1
  have hM : B ≤ M := h.2.2.trans (movingCutoff_mono (by omega))
  have hd : 0 < M/B := Nat.div_pos hM hB
  have hh := Nat.pow_log_le_self 2 hd.ne'
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (M/B)
  have he : lastRadius Z = 2^(Nat.log 2 (M/B))*B := by simp [lastRadius,upperLevels,M,B]
  rw [he]
  refine ⟨Nat.mul_pos (by positivity) hB,(Nat.mul_le_mul_right B hh).trans (Nat.div_mul_le_self ..),?_⟩
  exact (Nat.div_lt_iff_lt_mul hB).mp hu

theorem upperBand_parameters : ∀ᶠ Z : ℕ in atTop,
    let U : ℝ := lastRadius Z
    let B : ℝ := lowerRadius Z
    0 < B ∧ 1 ≤ Real.log Z ∧ 1 ≤ U ∧
    (Z:ℝ)^(1/12:ℝ) ≤ 2*B ∧
    1+Real.log (4*U^2) ≤ 7*Real.log Z ∧
    U^(1+(1/8:ℝ)) ≤ (2:ℝ)^(27/32:ℝ)*(Z:ℝ)^(27/32:ℝ) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [lowerRadius_bounds,upperLevels_cover,ht.eventually_ge_atTop 1,eventually_ge_atTop 2]
    with Z hB hU hl h₂
  let U : ℝ := lastRadius Z
  have h₁ : (1:ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by omega)
  have hp : (0:ℝ) < Z := by linarith
  have hup : U ≤ (2*(Z:ℝ))^(3/4:ℝ) := by
    have hh := (Nat.cast_le (α := ℝ)).mpr hU.2.1
    apply hh.trans
    unfold movingCutoff; push_cast
    exact Nat.floor_le (by positivity)
  have hu' : 1 ≤ U := by dsimp [U]; exact_mod_cast hU.1
  have hu : U ≤ 2*Z := hup.trans (by
    convert Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2*Z by linarith) (by norm_num : (3/4:ℝ) ≤ 1) using 1
    simp)
  have hlog := Real.log_le_log (by positivity : 0 < 4*U^2) (show 4*U^2 ≤ (2*(Z:ℝ))^2*4 by nlinarith only [pow_le_pow_left₀ (by linarith : 0 ≤ U) hu 2])
  rw [Real.log_mul (x := (2*(Z:ℝ))^2) (y := 4) (by positivity) (by norm_num),Real.log_pow,Real.log_mul (by norm_num) hp.ne',
    show Real.log 4 = 2*Real.log 2 by simpa only [show (2:ℝ)^2=4 by norm_num,Nat.cast_ofNat] using Real.log_pow (2:ℝ) 2] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  have h2log := Real.log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast h₂ : (2:ℝ) ≤ Z)
  change 1 ≤ Real.log Z at hl
  refine ⟨by exact_mod_cast (show 0 < lowerRadius Z from hB.1),hl,hu',by linarith [hB.2.1],
    by change 1+Real.log (4*U^2) ≤ _; linarith,?_⟩
  change U^_ ≤ _
  apply (Real.rpow_le_rpow (by linarith) hup (by norm_num : (0:ℝ) ≤ 1+1/8)).trans_eq
  rw [← Real.rpow_mul (by positivity),show (3/4:ℝ)*(1+1/8)=27/32 by norm_num,
    Real.mul_rpow (by norm_num) hp.le]

end CommonPrime
