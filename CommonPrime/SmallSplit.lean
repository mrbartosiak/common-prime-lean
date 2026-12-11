module

public import CommonPrime.CancellationPowers
public import CommonPrime.MovingPrefix

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset Filter PrimeSum
open scoped Topology

def smallUpper (a Z v : ℕ) := centeredPrefix a (movingCutoff v^2) (primePhases v) -
  centeredPrefix a (smallRadius Z^2) (primePhases v)

private theorem covers {B M : ℕ} (hB : 0 < B) (hM : B ≤ M) :
    let j := Nat.log 2 (M/B)
    2^j*B ≤ M ∧ M < 2^(j+1)*B := by
  have hd : 0 < M/B := Nat.div_pos hM hB
  exact ⟨(Nat.mul_le_mul_right B (Nat.pow_log_le_self _ hd.ne')).trans (Nat.div_mul_le_self ..),
    (Nat.div_lt_iff_lt_mul hB).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)⟩

theorem smallRadius_bounds : ∀ᶠ Z : ℕ in atTop,
    0 < smallRadius Z ∧ base Z^5 ≤ 2*(smallRadius Z:ℝ) ∧ smallRadius Z ≤ movingCutoff Z := by
  filter_upwards [base_atTop.eventually_ge_atTop 2] with Z ht
  let t := base Z
  have ht' : 1 ≤ t := by change 2 ≤ t at ht; linarith
  have hh : 2 ≤ t^5 := ht.trans (le_self_pow₀ ht' (by decide))
  have hb : 1 ≤ smallRadius Z := Nat.le_floor (by norm_num; exact le_trans (by norm_num) hh)
  have he := Nat.lt_floor_add_one (t^5)
  change t^5 < (smallRadius Z:ℝ)+1 at he
  refine ⟨hb,by linarith,?_⟩
  apply Nat.floor_le_floor
  unfold base
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg Z)]
  apply Real.rpow_le_rpow_of_exponent_le
  · rw [← base_pow Z]; exact one_le_pow₀ ht'
  · norm_num

def smallLevels (Z : ℕ) := Nat.log 2 (movingCutoff (2*Z)/smallRadius Z)+1

/-- Sufficient upper-band decay at the smaller splitting radius used in
the direct proof of cancellation. Both endpoint prefixes use original n. -/
theorem smallMajorant_blocks (a : ℕ) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop,
    ∀ f : ℝ → ℕ → ℝ, (∀ K : ℝ, 1 ≤ K → (∑ v ∈ Ioc Z (2*Z), (f K v)^2) ≤ blockMajorant a Z K) →
    dyadicSquare Z (fun p ↦ ∑ i ∈ range (smallLevels Z), f (2^i*(smallRadius Z:ℝ)) p) ≤ C/base Z := by
  obtain ⟨C,hC,h⟩ := blockMajorant_band_estimate a ha (by norm_num : (0:ℝ)<1/8)
  obtain ⟨P,hP,hpars⟩ := mangoldt_parameters
  let Q := 17+2*P
  let D := 32*(1280*P*Q^3+120*C*P^2)
  have hP' : 0 ≤ P := by linarith
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  filter_upwards [h,hpars,smallRadius_bounds,base_atTop.eventually_ge_atTop 2,eventually_ge_atTop 2]
    with Z hZ hp hb ht hz
  intro f hf
  let t := base Z
  let B := smallRadius Z
  let M := movingCutoff (2*Z)
  let j := Nat.log 2 (M/B)
  let U := (2:ℝ)^j*B
  have ht' : 1 ≤ t := by change 2 ≤ t at ht; linarith
  have ht0 : 0 < t := by linarith
  have hz' : (0:ℝ)<Z := by exact_mod_cast (show 0<Z by omega)
  have hBM : B ≤ M := hb.2.2.trans (movingCutoff_mono (by omega))
  obtain ⟨hlo,_⟩ := covers hb.1 hBM
  have hU : 0 < U := by
    have hb' : (0:ℝ) < B := by exact_mod_cast hb.1
    dsimp [U]; positivity
  have hUB : U ≤ (2*(Z:ℝ))^(3/4:ℝ) := by
    have hh : U ≤ M := by dsimp [U,j]; exact_mod_cast hlo
    apply hh.trans; unfold M movingCutoff; push_cast; exact Nat.floor_le (by positivity)
  have hZU : U ≤ 2*Z := hUB.trans (by
    convert Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2*Z by linarith [(by exact_mod_cast (show 1 ≤ Z by omega) : (1:ℝ) ≤ Z)])
      (by norm_num : (3/4:ℝ) ≤ 1) using 1; simp)
  have hlog0 : 0 ≤ Real.log Z := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Z by omega))
  have hp' := hp Z (by omega) (by omega)
  have hlog : Real.log Z ≤ P*t := (Real.log_le_log hz' (by linarith)).trans hp'.2.2.2.2.1
  have hlg : 1+Real.log (4*U^2) ≤ Q*t := by
    have hh := Real.log_le_log (by positivity : 0 < 4*U^2) (show 4*U^2 ≤ 16*(Z:ℝ)^2 by
      nlinarith only [pow_le_pow_left₀ hU.le hZU 2])
    rw [Real.log_mul (x := 16) (by norm_num) (by positivity),Real.log_pow] at hh
    norm_num only [Nat.cast_ofNat] at hh
    dsimp [Q]; nlinarith only [hh,hlog,Real.log_le_self (by norm_num : (0:ℝ)≤16),ht']
  have hg : 2*(Nat.log 2 Z:ℝ)+3 ≤ 3*P*t := by
    have hh := hp'.2.2.2.2.2
    change _ ≤ P*t at hh
    linarith only [hh,Nat.cast_nonneg (α := ℝ) (Nat.log 2 Z)]
  have he : U^(1+(1/8:ℝ)) ≤ 4*t^9000 := by
    apply (Real.rpow_le_rpow hU.le hUB (by norm_num)).trans
    rw [← Real.rpow_mul (by positivity),show (3/4:ℝ)*(1+1/8)=27/32 by norm_num,
      Real.mul_rpow (by norm_num) hz'.le,← base_pow Z,← Real.rpow_natCast_mul ht0.le]
    apply mul_le_mul
    · calc
        (2:ℝ)^(27/32:ℝ) ≤ 2^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := by norm_num
    · rw [← Real.rpow_natCast t 9000]; apply Real.rpow_le_rpow_of_exponent_le ht'; norm_num
    · positivity
    · norm_num
  have hblock := hZ B (j+1) (by exact_mod_cast hb.1 : (1:ℝ)≤B) (by omega) f hf
  simp only [Nat.add_sub_cancel] at hblock
  apply hblock.trans
  have hb' : (0:ℝ)<B := by exact_mod_cast hb.1
  have hl0 : 0 ≤ 1+Real.log (4*U^2) := by
    have h₁ : 1 ≤ U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by exact_mod_cast hb.1)
    have hh := Real.log_nonneg (by nlinarith [sq_nonneg (U-1)] : 1 ≤ 4*U^2)
    linarith
  have d : 10*Real.log Z*(64*(1+Real.log (4*U^2))^3/B) ≤ 1280*P*Q^3/t := by
    rw [← mul_div_assoc,div_le_div_iff₀ hb' ht0]
    calc
      _ ≤ 10*(P*t)*(64*(Q*t)^3)*t := by gcongr
      _ = 640*P*Q^3*t^5 := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hb.2.1 (show 0 ≤ P*Q^3 by positivity)]
  have e : 10*Real.log Z*((2*(Nat.log 2 Z:ℝ)+3)*(C*U^(1+(1/8:ℝ)))/Z) ≤ 120*C*P^2/t := by
    rw [← mul_div_assoc,div_le_div_iff₀ hz' ht0]
    conv_rhs => rw [← base_pow Z]
    calc
      _ ≤ 10*(P*t)*((3*P*t)*(C*(4*t^9000)))*t := by gcongr
      _ = 120*C*P^2*t^9003 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' (by decide)) (by positivity)
  change 32*(_+_) ≤ D/t
  rw [show D/t = 32*((1280*P*Q^3/t)+(120*C*P^2/t)) by dsimp [D]; ring]
  exact mul_le_mul_of_nonneg_left (add_le_add d e) (by norm_num)

theorem smallUpper_bound (a : ℕ) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop,
    dyadicSquare Z (fun p ↦ Real.pi*smallUpper a Z p) ≤ C/base Z := by
  obtain ⟨C,hC,h⟩ := smallMajorant_blocks a ha
  refine ⟨C,hC,?_⟩
  filter_upwards [h,smallRadius_bounds] with Z hZ hb
  let B := smallRadius Z
  let M := movingCutoff (2*Z)
  let j := Nat.log 2 (M/B)
  have hBM : B ≤ M := hb.2.2.trans (movingCutoff_mono (by omega))
  obtain ⟨_,hhi⟩ := covers hb.1 hBM
  have same (p : ℕ) (hmem : p ∈ dyadicPrimes3 Z) :
      ∑ i ∈ range (j+1), Real.pi*upperBlock a (2^i*B) p = Real.pi*smallUpper a Z p := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_dyadicPrimes3.mp hmem).1
    rw [← mul_sum,upperBand_sub_prefix,min_eq_right (Nat.pow_le_pow_left ((movingCutoff_mono hu).trans hhi.le) 2),
      min_eq_left (Nat.pow_le_pow_left (hb.2.2.trans (movingCutoff_mono hl.le)) 2)]
    rfl
  have eq : dyadicSquare Z (fun p ↦ Real.pi*smallUpper a Z p) =
      dyadicSquare Z (fun p ↦ ∑ i ∈ range (j+1), Real.pi*upperBlock a (2^i*B) p) := by
    unfold dyadicSquare; congr 1; apply sum_congr rfl; intro p h; exact congrArg (·^2) (same p h).symm
  rw [eq]
  exact hZ (fun K p ↦ Real.pi*upperBlock a K p) (fun K _ ↦ upperBlock_gram a Z K)

end CommonPrime
