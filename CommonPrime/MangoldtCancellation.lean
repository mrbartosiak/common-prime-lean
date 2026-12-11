module

public import CommonPrime.VaughanEstimate
public import CommonPrime.CancellationPowers
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open ArithmeticFunction Finset Real Filter
open scoped ArithmeticFunction Topology

/-- Uniform power saving at all prefix endpoints up to 2Z. The input describes
only integer geometric sums, which have a concrete algebraic bound for disk phases. -/
theorem mangoldt_cancellation {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ θ : ℝ, HarmonicBound θ (K₀*base Z^30) →
      ∀ N : ℕ, N ≤ 2*Z → ‖expPrefix N Λ θ‖ ≤ C*base Z^9960 := by
  obtain ⟨P₀,hP₀,h⟩ := mangoldt_parameters
  let P := max K₀ P₀
  have hP : 1 ≤ P := hP₀.trans (le_max_right ..)
  let C := P+3*P^2+4*P^3*Real.sqrt (2+4*P)
  have hP' : 0 ≤ P := by linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [h,base_atTop.eventually_ge_atTop 2] with Z hp ht
  intro θ hθ N hN
  let t := base Z
  have ht' : 0 ≤ t := by change 2 ≤ t at ht; linarith
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · simp [expPrefix]; positivity
  obtain ⟨hu,hd,hdu,hdiv,hlog,hlog₂⟩ := hp N hn hN
  have hK : 0 ≤ K₀*t^30 := by positivity
  have hA : 0 ≤ P₀*t := mul_nonneg (by linarith) ht'
  have hv := vaughan_exp_estimate hn hu hd hdu hK hA hθ hdiv
  apply hv.trans
  have hscale : P₀*t ≤ P*t := mul_le_mul_of_nonneg_right (le_max_right ..) ht'
  have hN' : (N:ℝ) ≤ 2*t^10000 := by rw [show t^10000=(Z:ℝ) from base_pow Z]; exact_mod_cast hN
  exact cancellation_powers ht hK hA (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N]))
    (by positivity) (Nat.cast_nonneg _) hP (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    hscale (hlog.trans hscale) (hlog₂.trans hscale) hN'

/-- The nonprime terms in a twisted von Mangoldt sum cost at most the ordinary
prime-power mass, for which the library's explicit Chebyshev bound suffices. -/
theorem proper_powers_error (N : ℕ) (hN : 0 < N) (θ : ℝ) :
    ‖expPrefix N Λ θ-∑ p ∈ Ioc 0 N with p.Prime, ((Real.log p:ℝ):ℂ)*osc (p*θ)‖ ≤
      2*Real.sqrt N*Real.log N := by
  let f (n : ℕ) := (Λ n:ℂ)*osc (n*θ)
  have he : ∑ p ∈ Ioc 0 N with p.Prime, ((Real.log p:ℝ):ℂ)*osc (p*θ) =
      ∑ p ∈ Ioc 0 N with p.Prime, f p := by
    apply sum_congr rfl; intro p hp; dsimp only [f]; rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [he]; change ‖(∑ p ∈ Ioc 0 N, f p)-_‖ ≤ _
  rw [← sum_filter_add_sum_filter_not (Ioc 0 N) Nat.Prime f,add_sub_cancel_left]
  apply (norm_sum_le ..).trans
  simp only [f,norm_mul,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
  have hh := Chebyshev.psi_sub_theta_eq_sum_not_prime (N:ℝ)
  rw [Nat.floor_natCast] at hh
  rw [← hh]
  exact (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by exact_mod_cast hN))

def primeLogPrefix (N : ℕ) (θ : ℝ) :=
  ∑ p ∈ Ioc 0 N with p.Prime, ((Real.log p:ℝ):ℂ)*osc (p*θ)

theorem weighted_prime_cancellation {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ θ : ℝ, HarmonicBound θ (K₀*base Z^30) →
      ∀ N : ℕ, N ≤ 2*Z → ‖primeLogPrefix N θ‖ ≤ C*base Z^9960 := by
  obtain ⟨C,hC,h⟩ := mangoldt_cancellation hK₀
  obtain ⟨P,hP,hp⟩ := mangoldt_parameters
  refine ⟨C+4*P,by linarith,?_⟩
  filter_upwards [h,hp,base_atTop.eventually_ge_atTop 2] with Z hZ hp ht
  intro θ hθ N hN
  let t := base Z
  have ht' : 1 ≤ t := by change 2 ≤ t at ht; linarith
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · simp [primeLogPrefix]; positivity
  have hlog := (hp N hn hN).2.2.2.2.1
  have hN' : (N:ℝ) ≤ 2*t^10000 := by rw [show t^10000=(Z:ℝ) from base_pow Z]; exact_mod_cast hN
  have hs : Real.sqrt N ≤ 2*t^5000 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith only [hN',sq_nonneg (t^5000)]
  have he := proper_powers_error N hn θ
  change ‖expPrefix N Λ θ-primeLogPrefix N θ‖ ≤ _ at he
  have hh := norm_sub_le (expPrefix N Λ θ) (expPrefix N Λ θ-primeLogPrefix N θ)
  rw [sub_sub_cancel] at hh
  apply hh.trans ((add_le_add (hZ θ hθ N hN) he).trans ?_)
  have hl := Real.log_le_log (by positivity : 0 < (N:ℝ)) (by linarith : (N:ℝ) ≤ N+1)
  have hpos : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hn)
  have hc := mul_le_mul hs (hl.trans hlog) hpos (by positivity : 0 ≤ 2*t^5000)
  have hlast := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht' (by decide : 5001 ≤ 9960)) (by linarith : 0 ≤ P)
  change _ ≤ (C+4*P)*t^9960
  change _ ≤ P*t at hlog
  nlinarith only [hc,hlast]

end CommonPrime.PrimeSum
