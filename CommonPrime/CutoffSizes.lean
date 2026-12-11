module

public import CommonPrime.JointParameters

@[expose] public section
noncomputable section
namespace CommonPrime
open Real PrimeSum Filter
open scoped Topology

theorem lawNormCutoff_le_size (d Z : ℕ) (ht : 0 ≤ loglogSize Z) :
    (lawNormCutoff d Z:ℝ) ≤ loglogSize Z :=
  (Nat.floor_le (by positivity)).trans (div_le_self ht (by linarith [Nat.cast_nonneg (α := ℝ) d]))

theorem lawCutoff_tail (d : ℕ) : ∀ᶠ Z : ℕ in atTop, 0 < lawNormCutoff d Z ∧
    lawNormCutoff d Z ≤ smallRadius Z^2 ∧
    1/base Z ≤ 1/(lawNormCutoff d Z:ℝ)^(3/8:ℝ) := by
  have hh := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/10000)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [loglogSize_atTop.eventually_ge_atTop 0,(lawNormCutoff_atTop d).eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hh,eventually_ge_atTop 1] with Z ht hH h hz
  have zp : (1:ℝ) ≤ Z := by exact_mod_cast hz
  have logpos := Real.log_nonneg zp
  have hb : Real.log Z ≤ base Z := by
    simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg logpos,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg Z) _),base] using h
  have hbase := (lawNormCutoff_le_size d Z ht).trans ((Real.log_le_self logpos).trans hb)
  have H1 : (1:ℝ) ≤ lawNormCutoff d Z := by exact_mod_cast hH
  have b1 := H1.trans hbase
  have hS : lawNormCutoff d Z ≤ smallRadius Z := Nat.le_floor (hbase.trans (le_self_pow₀ b1 (by decide)))
  refine ⟨hH,hS.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _),?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  have := Real.rpow_le_rpow_of_exponent_le H1 (by norm_num : (3/8:ℝ) ≤ 1)
  exact (this.trans_eq (Real.rpow_one _)).trans hbase

theorem lawCutoff_rate (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop,
    (lawNormCutoff d Z:ℝ)^(-(1/8:ℝ)) ≤ C*lawRate Z := by
  let b := 64*((d:ℝ)+1)
  have bp : 0 < b := by dsimp [b]; positivity
  refine ⟨(2*b)^(1/8:ℝ),by positivity,?_⟩
  filter_upwards [loglogSize_atTop.eventually_ge_atTop 1,(lawNormCutoff_atTop d).eventually_ge_atTop 1] with Z ht hH
  let t := loglogSize Z
  let H := lawNormCutoff d Z
  have tpos : 0 < t := by linarith only [show 1≤t from ht]
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have cut := Nat.lt_floor_add_one (t/b)
  change t/b < (H:ℝ)+1 at cut
  have lower : t/(2*b) ≤ (H:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [(div_lt_iff₀ bp).mp cut,mul_le_mul_of_nonneg_right h1 bp.le]
  apply (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < t/(2*b)) lower (by norm_num : -(1/8:ℝ) ≤ 0)).trans_eq
  change _ = _*t^(-(1/8:ℝ))
  rw [Real.div_rpow tpos.le (by positivity),Real.rpow_neg (by positivity : 0 ≤ 2*b)]
  rw [div_inv_eq_mul,mul_comm]

theorem lawHeight_logs : ∀ᶠ Z : ℕ in atTop, 10 ≤ lawHeight Z ∧
    1+Real.log (4*(Z:ℝ)) ≤ lawHeight Z ∧ (Nat.log 2 (2*Z):ℝ)+1 ≤ lawHeight Z := by
  filter_upwards [loglogSize_atTop.eventually_ge_atTop 32,eventually_ge_atTop 2] with Z ht hz
  let t := loglogSize Z
  have zpos : (1:ℝ)<Z := by exact_mod_cast hz
  have logpos := Real.log_pos zpos
  have he : Real.exp t = Real.log Z := Real.exp_log logpos
  have t32 : 32 ≤ t := ht
  have e32 : 32 ≤ Real.exp t := by linarith only [t32,Real.add_one_le_exp t]
  have t2 : 2*t ≤ t^10 := by
    have := pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide : 2 ≤ 10)
    nlinarith only [this,mul_le_mul_of_nonneg_right (by linarith only [t32] : 2 ≤ t) (by linarith : 0 ≤ t)]
  have room : 8*(1+Real.log Z) ≤ (lawHeight Z:ℝ) := by
    change 8*(1+Real.log Z) ≤ (⌊Real.exp (t^10)⌋₊:ℝ)
    have hh := Nat.sub_one_lt_floor (Real.exp (t^10))
    have hprod := mul_le_mul_of_nonneg_right e32 (Real.exp_pos t).le
    have hpow : Real.exp t*Real.exp t ≤ Real.exp (t^10) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    rw [he] at hprod hpow e32
    linarith
  have l4 := Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by linarith : (Z:ℝ) ≠ 0)
  have l2 := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith : (Z:ℝ) ≠ 0)
  have log2 := Real.log_two_gt_d9
  have l := Real.natLog_le_logb (2*Z) 2
  rw [Real.logb] at l; push_cast at l; rw [l2] at l
  have l' := (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mp l
  have lnpos := Nat.cast_nonneg (α := ℝ) (Nat.log 2 (2*Z))
  refine ⟨by exact_mod_cast (show (10:ℝ) ≤ lawHeight Z by linarith [he]),by rw [l4]; linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)],?_⟩
  nlinarith only [lnpos,room,l',Real.log_two_lt_d9,mul_le_mul_of_nonneg_left
    (by linarith only [log2] : (1/2:ℝ) ≤ Real.log 2) lnpos,logpos]

end CommonPrime
