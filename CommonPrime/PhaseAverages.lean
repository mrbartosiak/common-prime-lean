module

public import CommonPrime.PrimeCancellation
public import CommonPrime.DyadicTransfer

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open Real Filter Finset Census
open scoped Topology

theorem smallRadius_atTop : Tendsto smallRadius atTop atTop := by
  apply tendsto_atTop.mpr; intro n
  filter_upwards [base_atTop.eventually_ge_atTop (max 1 (n:ℝ))] with Z hZ
  change n ≤ ⌊base Z^5⌋₊; apply Nat.le_floor
  exact ((le_max_right ..).trans hZ).trans (le_self_pow₀ ((le_max_left ..).trans hZ) (by decide))

private theorem log_small : ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ Z : ℕ in atTop, Real.log Z ≤ P*base Z := by
  obtain ⟨P,hP,h⟩ := mangoldt_parameters
  refine ⟨P,by linarith,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with Z hZ h₁
  exact (Real.log_le_log (by positivity) (show (Z:ℝ) ≤ Z+1 by linarith)).trans ((hZ Z h₁ (by omega)).2.2.2.2.1)

private theorem norm_ratio {x : ℂ} {n Z : ℕ} {C P q : ℝ} (hC : 0 ≤ C) (_hP : 0 ≤ P)
    (hq : 0 ≤ q) (ht : 0 < base Z) (hn : (Z:ℝ) ≤ q*n*Real.log Z)
    (hlog : Real.log Z ≤ P*base Z) (hx : ‖x‖ ≤ C*base Z^9960) :
    ‖x/(n:ℂ)‖ ≤ q*C*P/base Z^39 := by
  have hz : (0:ℝ) < Z := by rw [← base_pow Z]; positivity
  have hn' : 0 < n := by
    by_contra! h
    have hh : n = 0 := by omega
    rw [hh] at hn
    simp at hn
    simp [hn] at hz
  have hnn : (0:ℝ) < n := by exact_mod_cast hn'
  rw [norm_div,Complex.norm_natCast,div_le_div_iff₀ hnn (by positivity)]
  have he : base Z^10000 ≤ q*(n:ℝ)*(P*base Z) :=
    (base_pow Z).le.trans (hn.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))
  have ht' : base Z^9999 ≤ q*n*P := by
    apply le_of_mul_le_mul_right _ ht
    calc
      _ = base Z^10000 := by ring
      _ ≤ _ := by nlinarith only [he]
  calc
    _ ≤ C*base Z^9960*base Z^39 := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = C*base Z^9999 := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left ht' hC]

/-- Uniform off-diagonal cancellation on the actual dyadic prime sample,
including both signs and the sum diagonal for the slowly growing cutoff. -/
theorem dyadic_phase_mean_bound (a : ℕ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ m n : ℕ, Real.sqrt m ≤ smallRadius Z →
      Real.sqrt n ≤ smallRadius Z → ¬IsSquare (a*m) → ∀ α : ℝ,
      (α=lambda a m+lambda a n ∨ (m ≠ n ∧ α=lambda a m-lambda a n)) →
      ‖(∑ p ∈ dyadicPrimes3 Z, osc (p*α))/(dyadicPrimes3 Z).card‖ ≤ C/base Z^39 := by
  obtain ⟨C,hC,h⟩ := disk_phase_prime_bound a ha
  obtain ⟨P,hP,hlog⟩ := log_small
  refine ⟨10*(C+C)*P,by positivity,?_⟩
  filter_upwards [h,hlog,dyadic_prime_count_bounds,base_atTop.eventually_gt_atTop 0] with Z hZ hl hn ht
  intro m n hm hn' hi α hα
  have hh := hZ m n hm hn' hi α hα
  have eq : ∑ p ∈ dyadicPrimes3 Z, osc (p*α) = residuePrefix (2*Z) α-residuePrefix Z α := by
    apply eq_sub_of_add_eq
    exact sum_sdiff (primes3_mono (by omega))
  apply norm_ratio (by positivity) hP (by norm_num) ht hn.1 hl
  rw [eq]
  exact (norm_sub_le ..).trans (add_le_add (hh _ le_rfl) (hh _ (by omega)) |>.trans_eq (by ring))

/-- The actual prime prefix converges at every fixed nonconstant phase used
in a squared affine loss. No equidistribution assumption occurs here. -/
theorem prefix_phase_mean_zero (a : ℕ) (ha : 0 < a) (m n : ℕ) (hi : ¬IsSquare (a*m)) (α : ℝ)
    (hα : α=lambda a m+lambda a n ∨ (m ≠ n ∧ α=lambda a m-lambda a n)) :
    Tendsto (fun T ↦ residuePrefix T α / ((primes3 T).card:ℂ)) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := disk_phase_prime_bound a ha
  obtain ⟨P,hP,hlog⟩ := log_small
  have hden := primes3_density.eventually (Ioi_mem_nhds (by norm_num : (1:ℝ)/3<1/2))
  have hs : Tendsto (fun Z ↦ (smallRadius Z:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp smallRadius_atTop
  have hb : ∀ᶠ T : ℕ in atTop, ‖residuePrefix T α/((primes3 T).card:ℂ)‖ ≤ (3*C*P)/base T^39 := by
    filter_upwards [h,hlog,hden,hs.eventually_ge_atTop (Real.sqrt m),hs.eventually_ge_atTop (Real.sqrt n),
      base_atTop.eventually_gt_atTop 0,eventually_ge_atTop 1] with T hT hl hn hm hn' ht h₁
    have hz : (0:ℝ)<T := by exact_mod_cast h₁
    change 1/3 < ((primes3 T).card:ℝ)*Real.log T/T at hn
    have hcnt : (T:ℝ) ≤ 3*(primes3 T).card*Real.log T := by nlinarith only [(lt_div_iff₀ hz).mp hn]
    exact norm_ratio hC hP (by norm_num) ht hcnt hl (hT m n hm hn' hi α hα _ (by omega))
  exact squeeze_zero_norm' hb (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 39 ≠ 0)).comp base_atTop))

end CommonPrime.PrimeSum
