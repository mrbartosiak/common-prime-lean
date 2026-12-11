module

public import CommonPrime.PrimeBlocks
public import CommonPrime.Cumulative

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset Filter
open scoped Topology Real

theorem dyadic_card_add (Z : ℕ) :
    (dyadicPrimes3 Z).card + (primes3 Z).card = (primes3 (2*Z)).card := by
  apply card_sdiff_add_card_eq_card (primes3_mono (by omega))

theorem primes3_card_atTop : Tendsto (fun T ↦ (primes3 T).card) atTop atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp dyadic_prime_count_bounds
  have large (m : ℕ) : ∃ t, m ≤ (primes3 t).card := by
    induction m with
    | zero => exact ⟨0,Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨t,ht⟩ := ih
      let z := max (max N t) 1
      have hN' : N ≤ z := (le_max_left ..).trans (le_max_left ..)
      have ht' : t ≤ z := (le_max_right ..).trans (le_max_left ..)
      have hz : 1 ≤ z := le_max_right .. 
      have h₁ := (hN z hN').1
      have hpos : 0 < (dyadicPrimes3 z).card := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h] at h₁
        simp at h₁; omega
      exact ⟨2*z,by have := dyadic_card_add z; have := ht.trans (card_le_card (primes3_mono ht')); omega⟩
  apply tendsto_atTop.mpr; intro m
  obtain ⟨t,ht⟩ := large m
  filter_upwards [eventually_ge_atTop t] with T hT
  exact ht.trans (card_le_card (primes3_mono hT))

/-- Fixed function, fixed dyadic bound. The factor three pays for rounding the
final upper endpoint to a power of two. The finite initial range vanishes. -/
theorem dyadic_to_cumulative (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ᶠ Z : ℕ in atTop, ∑ p ∈ dyadicPrimes3 Z, f p ≤ L*(dyadicPrimes3 Z).card)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ T : ℕ in atTop, primeAverage T f ≤ 3*L+ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let A (t : ℕ) := ∑ p ∈ primes3 t, f p
  let M := A (2^N)
  have he (k : ℕ) (hk : N ≤ k) : A (2^k) ≤ L*(primes3 (2^k)).card + M := by
    induction k, hk using Nat.le_induction with
    | base => exact le_add_of_nonneg_left (mul_nonneg hL (Nat.cast_nonneg _))
    | succ k hk ih =>
      let z := 2^k
      have hd := hN z (hk.trans (Nat.lt_two_pow_self.le))
      have hs := sum_sdiff (primes3_mono (show z ≤ 2*z by omega)) (f := f)
      change (∑ p ∈ dyadicPrimes3 z, f p) + A z = A (2*z) at hs
      have hc : ((dyadicPrimes3 z).card:ℝ)+(primes3 z).card = (primes3 (2*z)).card := by exact_mod_cast dyadic_card_add z
      rw [pow_succ',← hs,← hc,mul_add]
      change A z ≤ _ at ih
      linarith
  have hdiv : Tendsto (fun T ↦ M/((primes3 T).card:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp primes3_card_atTop)
  filter_upwards [hdiv.eventually (Iio_mem_nhds hε),eventually_ge_atTop (2^N),
    primes3_card_atTop.eventually_ge_atTop 1,dyadic_prime_count_bounds] with T hsmall hT hcard hdouble
  let k := Nat.log 2 T + 1
  have hk : N ≤ k := (Nat.le_log_of_pow_le (by decide : 1 < 2) hT).trans (Nat.le_succ _)
  have hT' : T ≠ 0 := (lt_of_lt_of_le (by positivity) hT).ne'
  have hu : 2^k ≤ 2*T := by dsimp [k]; rw [pow_succ']; gcongr; exact Nat.pow_log_le_self _ hT'
  have hl : T ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) T).le
  have hA := sum_le_sum_of_subset_of_nonneg (primes3_mono hl) (fun p _ _ ↦ hf p)
  have hc : ((primes3 (2^k)).card:ℝ) ≤ (primes3 (2*T)).card := by exact_mod_cast card_le_card (primes3_mono hu)
  have hp : (0:ℝ) < (primes3 T).card := by exact_mod_cast (show 0 < (primes3 T).card from hcard)
  change M/((primes3 T).card:ℝ) < ε at hsmall
  apply (div_le_iff₀ hp).mpr
  change A T ≤ A (2^k) at hA
  change A T ≤ _
  nlinarith only [hA,he k hk,mul_le_mul_of_nonneg_left (hc.trans hdouble.2) hL,(div_lt_iff₀ hp).mp hsmall]

/-- The dyadic formulation of Lemma 4 suffices for the recorded cumulative
estimate. Every dyadic bound starts after a threshold that may depend on H. -/
theorem cumulative_of_dyadic (a : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ H : ℕ, 4 ≤ H → ∀ ε : ℝ, 0 < ε → ∀ᶠ Z : ℕ in atTop,
      ∑ p ∈ dyadicPrimes3 Z, (diskError a p-diskPrefix a H p)^2 ≤
        (C*(H:ℝ)^(-(1/2:ℝ))*Real.log (2*H)^4+ε)*(dyadicPrimes3 Z).card) : CumulativeEstimate a := by
  refine ⟨3*C,by positivity,?_⟩
  intro H hH ε hε
  have hh := dyadic_to_cumulative _ (fun p ↦ sq_nonneg (diskError a p-diskPrefix a H p))
    (by positivity) (h H hH (ε/6) (by positivity)) (ε := ε/2) (by positivity)
  filter_upwards [hh] with T hT
  linarith

end CommonPrime
