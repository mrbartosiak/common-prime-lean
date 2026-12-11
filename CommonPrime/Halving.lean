module

public import CommonPrime.DyadicTransfer

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset

/-- Prefix transfer for signed observables on the actual residue-three
primes, uniform in the observable. For odd endpoints the single omitted
integer is paid for in the dyadic hypothesis. -/
theorem signed_halving_bound (T X : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (f : ℕ → ℝ)
    (hf : ∀ p, |f p| ≤ 1) (hblock : ∀ z, X ≤ z → z ≤ T →
      |∑ p ∈ dyadicPrimes3 z, f p|+1 ≤ δ*(dyadicPrimes3 z).card) :
    |∑ p ∈ primes3 T, f p| ≤ 2*((X:ℝ)+1)+δ*(primes3 T).card := by
  let A (s : ℕ) := ∑ p ∈ primes3 s, f p
  have step (s : ℕ) : |A (s+1)-A s| ≤ 1 := by
    simp only [A,primes3,sum_filter,sum_range_succ,add_sub_cancel_left]
    split_ifs; exacts [hf _,by norm_num]
  have work (s : ℕ) (hs : s ≤ T) : |A s| ≤ 2*((X:ℝ)+1)+δ*(primes3 s).card := by
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      by_cases small : s ≤ 2*X+1
      · have hb := (abs_sum_le_sum_abs ..).trans (sum_le_sum (s := primes3 s) (fun p _ ↦ hf p))
        have hc : (primes3 s).card ≤ s+1 := (card_filter_le ..).trans_eq (card_range _)
        change |A s| ≤ _ at hb
        simp only [sum_const,nsmul_eq_mul,mul_one] at hb
        have lim : (s:ℝ)+1 ≤ 2*((X:ℝ)+1) := by exact_mod_cast (show s+1 ≤ 2*(X+1) by omega)
        exact (hb.trans ((by exact_mod_cast hc : ((primes3 s).card:ℝ) ≤ s+1).trans lim)).trans
          (le_add_of_nonneg_right (mul_nonneg hδ (Nat.cast_nonneg _)))
      · let z := s/2
        have hz : z < s := by dsimp [z]; omega
        have low : X ≤ z := by dsimp [z]; omega
        have hsz : 2*z ≤ s := by dsimp [z]; omega
        have parity : s = 2*z ∨ s = 2*z+1 := by dsimp [z]; omega
        have endpoint : |A s-A (2*z)| ≤ 1 := by
          rcases parity with e | e
          · rw [e]; norm_num
          · rw [e]; exact step _
        have split : (∑ p ∈ dyadicPrimes3 z, f p)+A z = A (2*z) := sum_sdiff (primes3_mono (by omega))
        have triangle : |A s| ≤ |A s-A (2*z)|+|∑ p ∈ dyadicPrimes3 z, f p|+|A z| := by
          calc
            _ = |(A s-A (2*z))+((∑ p ∈ dyadicPrimes3 z, f p)+A z)| := by rw [split,sub_add_cancel]
            _ ≤ _ := (abs_add_le ..).trans (by linarith only [abs_add_le (∑ p ∈ dyadicPrimes3 z, f p) (A z)])
        have hc : ((dyadicPrimes3 z).card:ℝ)+(primes3 z).card ≤ (primes3 s).card := by
          exact_mod_cast (dyadic_card_add z).le.trans (card_le_card (primes3_mono hsz))
        have hh := hblock z low (hz.le.trans hs)
        linarith only [triangle,endpoint,hh,ih z hz (hz.le.trans hs),mul_le_mul_of_nonneg_left hc hδ]
  exact work T le_rfl

end CommonPrime
