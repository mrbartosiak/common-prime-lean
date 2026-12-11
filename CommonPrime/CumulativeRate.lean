module

public import CommonPrime.Halving
public import CommonPrime.JointParameters

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset Filter
open scoped Topology

/-- All sample sizes between sqrt(T) and T have comparable double-log
rates, including real T at the final flooring step. -/
theorem lawRate_compare {z t : ℝ} (hz : 1<z) (ht : 1<t) (hbig : Real.log 4 ≤ Real.log (Real.log z))
    (hle : z ≤ t) (hzt : t ≤ z^4) : lawRate z ≤ 2*lawRate t := by
  have lp : 0 < Real.log z := Real.log_pos hz
  have ap : 0 < Real.log (Real.log z) := (Real.log_pos (by norm_num : (1:ℝ)<4)).trans_le hbig
  have hh := Real.log_le_log (by linarith : 0<t) hzt
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hlog := Real.log_le_log (Real.log_pos ht) hh
  rw [Real.log_mul (by norm_num) lp.ne'] at hlog
  have bp : 0 < Real.log (Real.log t) :=
    ap.trans_le (Real.log_le_log lp (Real.log_le_log (by linarith) hle))
  have low : Real.log (Real.log t)/2 ≤ Real.log (Real.log z) := by linarith
  apply (Real.rpow_le_rpow_of_nonpos (div_pos bp (by norm_num)) low (by norm_num : -(1/8:ℝ) ≤ 0)).trans
  unfold lawRate
  rw [Real.div_rpow bp.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg bp.le _)
  have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/8:ℝ) ≤ 1)
  simpa using hh

private theorem rate_log_product {z : ℝ} (hz : 1 ≤ Real.log (Real.log z)) (hl : 0 ≤ Real.log z) :
    1 ≤ Real.log z*lawRate z := by
  have hp : 0<Real.log (Real.log z) := by linarith
  rw [lawRate,Real.rpow_neg hp.le,← div_eq_mul_inv,one_le_div (Real.rpow_pos_of_pos hp _)]
  exact (Real.rpow_le_rpow_of_exponent_le hz (by norm_num : (1/8:ℝ) ≤ 1)).trans
    ((Real.rpow_one _).le.trans (Real.log_le_self hl))

private theorem eventual_log_square : ∀ᶠ T : ℕ in atTop, Real.log T^2 ≤ Real.sqrt T := by
  have q := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/2)).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually q] with T ht
  simpa only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log T)),one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg T) _),Real.sqrt_eq_rpow] using ht

theorem dyadic_nonempty_large : ∀ᶠ Z : ℕ in atTop, (dyadicPrimes3 Z).Nonempty := by
  filter_upwards [dyadic_prime_count_bounds,eventually_ge_atTop 1] with Z h hz
  apply Finset.card_pos.mp
  by_contra! hzero
  have := h.1; rw [Nat.eq_zero_of_le_zero hzero] at this; simp at this; omega

private theorem dyadic_unit_cost : ∀ᶠ Z : ℕ in atTop, 1 ≤ (dyadicPrimes3 Z).card*lawRate Z := by
  filter_upwards [dyadic_prime_count_bounds,eventual_log_square,loglogSize_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop 100] with Z h hlog hl hz
  have zp : (1:ℝ)<Z := by exact_mod_cast (show 1<Z by omega)
  have lpos := Real.log_pos zp
  have sqp : 10 ≤ Real.sqrt Z := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 10) (Nat.cast_nonneg _)).mpr (by norm_num; exact hz)
  have hZ : 10*Real.log Z^2 ≤ Z := by
    nlinarith only [mul_le_mul_of_nonneg_left hlog (by norm_num : (0:ℝ) ≤ 10),
      mul_le_mul_of_nonneg_right sqp (Real.sqrt_nonneg Z),Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) Z)]
  have lcard : Real.log Z ≤ (dyadicPrimes3 Z).card := by
    apply le_of_mul_le_mul_right _ (mul_pos (by norm_num : (0:ℝ)<10) lpos)
    nlinarith only [h.1,hZ]
  exact (rate_log_product hl lpos.le).trans (mul_le_mul_of_nonneg_right lcard (Real.rpow_nonneg (by linarith only [show 1 ≤ Real.log (Real.log Z) from hl]) _))

private theorem initial_prime_cost : ∀ᶠ T : ℕ in atTop,
    2*((Nat.sqrt T:ℝ)+1) ≤ 16*(primes3 T).card*lawRate T := by
  have dens := primes3_density.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/4<1/2))
  filter_upwards [dens,eventual_log_square,loglogSize_atTop.eventually_ge_atTop 1,eventually_ge_atTop 2]
    with T hden hlog hl ht
  have tp : (1:ℝ)<T := by exact_mod_cast ht
  have lp := Real.log_pos tp
  have ts : (Nat.sqrt T:ℝ) ≤ Real.sqrt T := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast Nat.sqrt_le' T)
  have hs : 1 ≤ Real.sqrt T := (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) (Nat.cast_nonneg _)).mpr (by simpa using tp.le)
  change 1/4 < ((primes3 T).card:ℝ)*Real.log T/T at hden
  have hc := (lt_div_iff₀ (by linarith : (0:ℝ)<T)).mp hden
  have small : 2*((Nat.sqrt T:ℝ)+1)*Real.log T^2 ≤ 4*T := by
    have hbound : 2*((Nat.sqrt T:ℝ)+1) ≤ 4*Real.sqrt T := by linarith
    have hmul := mul_le_mul hbound hlog (sq_nonneg _) (by positivity)
    nlinarith only [hmul,Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T)]
  have hleft : 2*((Nat.sqrt T:ℝ)+1)*Real.log T ≤ 16*(primes3 T).card := by
    apply le_of_mul_le_mul_right _ lp
    nlinarith only [small,hc]
  apply le_of_mul_le_mul_right _ lp
  have hrate := rate_log_product hl lp.le
  have hmul := mul_le_mul_of_nonneg_left hrate (by positivity : 0 ≤ 16*((primes3 T).card:ℝ))
  nlinarith only [hleft,hmul]

/-- A common threshold for all signed tests on the dyadic blocks gives a
common cumulative constant. The same test is used on every block. -/
theorem cumulative_signed_rate {J : Type} (f : J → ℕ → ℝ) (hf : ∀ j p, |f j p| ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ᶠ Z : ℕ in atTop, ∀ j,
      |∑ p ∈ dyadicPrimes3 Z, f j p| ≤ C*lawRate Z*(dyadicPrimes3 Z).card) :
    ∀ᶠ T : ℕ in atTop, ∀ j, |∑ p ∈ primes3 T, f j p| ≤
      (16+2*(C+1))*lawRate T*(primes3 T).card := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (dyadic_unit_cost.and
    (loglogSize_atTop.eventually_ge_atTop (Real.log 4))))
  filter_upwards [eventually_ge_atTop ((max 2 N)^2),initial_prime_cost] with T ht hcost
  let X := Nat.sqrt T
  have hX : max 2 N ≤ X := Nat.le_sqrt'.mpr ht
  have hT : (1:ℝ)<T := by exact_mod_cast (show 1<T by nlinarith only [ht,Nat.le_max_left 2 N])
  have l0 : 0 ≤ lawRate T := by
    have hz := (hN X ((le_max_right ..).trans hX)).2.2
    have hX2 : (2:ℝ) ≤ X := by exact_mod_cast (le_max_left 2 N).trans hX
    have hXT : (X:ℝ) ≤ T := by exact_mod_cast Nat.sqrt_le_self T
    have hl := Real.log_le_log (by linarith : (0:ℝ)<X) hXT
    have hll := Real.log_le_log (Real.log_pos (by linarith : (1:ℝ)<X)) hl
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    exact Real.rpow_nonneg (by change Real.log 4 ≤ Real.log (Real.log X) at hz; linarith) _
  intro j
  have ha := signed_halving_bound T X (by positivity : 0 ≤ 2*(C+1)*lawRate T) (f j) (hf j) (by
    intro z hXz hzT
    have zn : N ≤ z := (le_max_right ..).trans (hX.trans hXz)
    obtain ⟨hb,hu,hl⟩ := hN z zn
    have z2 : 2 ≤ z := (le_max_left ..).trans (hX.trans hXz)
    have zR : (2:ℝ) ≤ z := by exact_mod_cast z2
    have sq := Nat.lt_succ_sqrt' T
    have tz : (T:ℝ) ≤ (z:ℝ)^4 := by
      have hh : T ≤ (z+1)^2 := sq.le.trans (Nat.pow_le_pow_left (by omega) _)
      have hh' : (T:ℝ) ≤ ((z:ℝ)+1)^2 := by exact_mod_cast hh
      have e : (z:ℝ)+1 ≤ (z:ℝ)^2 := by nlinarith [mul_le_mul_of_nonneg_right zR (Nat.cast_nonneg (α := ℝ) z)]
      exact hh'.trans ((pow_le_pow_left₀ (by positivity) e 2).trans_eq (by ring))
    have rate := lawRate_compare (by linarith : (1:ℝ)<z) hT hl (by exact_mod_cast hzT) tz
    have bound := mul_le_mul_of_nonneg_right rate (show 0 ≤ (C+1)*(dyadicPrimes3 z).card by positivity)
    nlinarith only [hb j,hu,bound])
  linarith only [ha,hcost]

end CommonPrime
