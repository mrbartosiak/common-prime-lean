module

public import CommonPrime.SmallSplit
public import CommonPrime.RadicalField
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section
namespace CommonPrime
open Real PrimeSum Filter
open scoped Topology

def loglogSize (Z : ℕ) := Real.log (Real.log Z)
def lawNormCutoff (d Z : ℕ) := ⌊loglogSize Z/(64*((d:ℝ)+1))⌋₊
def lawHeight (Z : ℕ) := ⌊Real.exp ((loglogSize Z)^10)⌋₊
def lawRate (t : ℝ) := (Real.log (Real.log t))^(-(1/8:ℝ))

theorem loglogSize_atTop : Tendsto loglogSize atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

theorem lawNormCutoff_atTop (d : ℕ) : Tendsto (lawNormCutoff d) atTop atTop :=
  tendsto_nat_floor_atTop.comp (loglogSize_atTop.atTop_div_const (by positivity))

private theorem eventual_power_exp (c : ℝ) (hc : 0<c) (n : ℕ) {b : ℝ} (hb : 0<b) :
    ∀ᶠ t : ℝ in atTop, c*t^n ≤ Real.exp (b*t) := by
  have hh := (isLittleO_pow_exp_pos_mul_atTop n hb).bound (inv_pos.mpr hc)
  filter_upwards [hh,eventually_ge_atTop (0:ℝ)] with t h ht
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht n),abs_of_pos (Real.exp_pos _)] at h
  calc _ ≤ c*(c⁻¹*Real.exp (b*t)) := mul_le_mul_of_nonneg_left h hc.le
       _ = _ := by field_simp

private theorem floor_exp_room {t x : ℝ} (hx : 1 ≤ x) (h : 2*x ≤ Real.exp (t^10)) :
    x ≤ (⌊Real.exp (t^10)⌋₊:ℝ) := by linarith only [Nat.sub_one_lt_floor (Real.exp (t^10)),hx,h]

/-- Every fixed polynomial in log log Z fits in the height allowance. -/
theorem lawHeight_polynomial (C : ℝ) (hC : 1 ≤ C) (k : ℕ) : ∀ᶠ Z : ℕ in atTop,
    C*(loglogSize Z)^k ≤ (lawHeight Z:ℝ) := by
  filter_upwards [loglogSize_atTop.eventually (eventual_power_exp (2*C) (by linarith) k (b := 1) zero_lt_one),
    loglogSize_atTop.eventually_ge_atTop 1] with Z h ht
  let t := loglogSize Z
  change 1 ≤ t at ht
  apply floor_exp_room (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ht))
  calc
    _ = (2*C)*t^k := by ring
    _ ≤ Real.exp (1*t) := h
    _ ≤ _ := Real.exp_le_exp.mpr (by simpa using le_self_pow₀ ht (by decide : 10 ≠ 0))

/-- The exponentially many polynomial coefficients of a degree H^4 test
also fit. The exponent d is fixed with the family. -/
theorem lawHeight_coefficients (d : ℕ) : ∀ᶠ Z : ℕ in atTop,
    (2:ℝ)^(d*(lawNormCutoff d Z)^4) ≤ lawHeight Z := by
  filter_upwards [loglogSize_atTop.eventually_ge_atTop (max 2 (2*(d:ℝ)+2))] with Z h
  let t := loglogSize Z
  let H := lawNormCutoff d Z
  have t2 : 2 ≤ t := (le_max_left ..).trans h
  have td : 2*(d:ℝ)+2 ≤ t := (le_max_right ..).trans h
  have t1 : 1 ≤ t := by linarith
  have hH : (H:ℝ) ≤ t := (Nat.floor_le (by dsimp [t] at *; positivity)).trans (div_le_self (by linarith)
    (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  have hpow : (d:ℝ)*H^4+1 ≤ t^10 := by
    have d' : (d:ℝ) ≤ t := by linarith
    have hh := mul_le_mul d' (pow_le_pow_left₀ (Nat.cast_nonneg H) hH 4) (by positivity) (by linarith : 0≤t)
    have h5 : 1 ≤ t^5 := one_le_pow₀ t1
    have h6 : t^6 ≤ t^10 := pow_le_pow_right₀ t1 (by decide)
    nlinarith only [hh,h5,h6,mul_le_mul_of_nonneg_right t2 (pow_nonneg (by linarith : 0≤t) 5)]
  apply floor_exp_room (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  calc
    _ ≤ Real.exp 1*(Real.exp 1)^(d*H^4) := by gcongr <;> exact Real.exp_one_gt_two.le
    _ = Real.exp (1+(d:ℝ)*H^4) := by rw [Real.exp_add,← Real.exp_nat_mul]; push_cast; ring_nf
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

/-- R^(6100 D²) ≤ Z at the actual degree, uniformly over sets of no more
than dH nonconstant phases. -/
theorem lawHeight_field (d : ℕ) : ∀ᶠ Z : ℕ in atTop, ∀ s : Finset ℕ,
    s.card ≤ d*lawNormCutoff d Z →
    (lawHeight Z:ℝ)^(6100*(Module.finrank ℚ (radicalField s))^2) ≤ Z := by
  filter_upwards [loglogSize_atTop.eventually (eventual_power_exp 6100 (by norm_num) 10
    (by norm_num : (0:ℝ)<1/2)),loglogSize_atTop.eventually_ge_atTop 1,eventually_ge_atTop 2] with Z h ht hz
  intro s hs
  let t := loglogSize Z
  let H := lawNormCutoff d Z
  let D := Module.finrank ℚ (radicalField s)
  have z1 : (1:ℝ)<Z := by exact_mod_cast hz
  have tpos : 0 < t := by linarith only [show 1 ≤ t from ht]
  have logZ : Real.exp t = Real.log Z := Real.exp_log (Real.log_pos z1)
  have hH : (H:ℝ) ≤ t/(64*((d:ℝ)+1)) := Nat.floor_le (by positivity)
  have card : (s.card:ℝ) ≤ t/64 := by
    have hh : (s.card:ℝ) ≤ d*(H:ℝ) := by exact_mod_cast hs
    have hH' := (le_div_iff₀ (by positivity)).mp hH
    linarith [Nat.cast_nonneg (α := ℝ) H]
  have dD : (D:ℝ) ≤ Real.exp (t/64) := by
    calc
      _ ≤ (2:ℝ)^s.card := by exact_mod_cast radicalField_degree s
      _ ≤ (Real.exp 1)^s.card := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = Real.exp (s.card:ℝ) := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := Real.exp_le_exp.mpr card
  have d2 : (D:ℝ)^2 ≤ Real.exp (t/32) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg D) dD 2).trans_eq
    rw [← Real.exp_nat_mul]; congr 1; norm_num; ring
  have he : 6100*(D:ℝ)^2*t^10 ≤ Real.log Z := by
    calc
      _ ≤ Real.exp (t/32)*Real.exp ((1/2)*t) := by
        have hprod := mul_le_mul d2 h (by positivity) (Real.exp_pos _).le
        linarith only [hprod]
      _ ≤ _ := by rw [← Real.exp_add,← logZ]; exact Real.exp_le_exp.mpr (by linarith)
  apply (pow_le_pow_left₀ (Nat.cast_nonneg (lawHeight Z)) (Nat.floor_le (Real.exp_pos _).le) _).trans
  rw [← Real.exp_nat_mul]
  change Real.exp ((6100*D^2:ℕ)*t^10) ≤ Z
  push_cast
  exact (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (by linarith))

end CommonPrime
