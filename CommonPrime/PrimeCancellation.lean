module

public import CommonPrime.MangoldtCancellation
public import CommonPrime.PrimeCharacters

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open ArithmeticFunction Finset Real Filter
open scoped Topology

private theorem sum_primes_shift (k : ℕ) (f : ℕ → ℂ) :
    ∑ p ∈ (Ioc 0 (k+1)).filter Nat.Prime, f p =
      ∑ i ∈ range k, if (i+2).Prime then f (i+2) else 0 := by
  induction k with
  | zero => simp [sum_filter,Nat.not_prime_one]
  | succ k ih =>
    rw [sum_filter,sum_Ioc_succ_top (Nat.zero_le _),← sum_filter,ih,sum_range_succ]

theorem primePrefix_of_log_bound {θ B : ℝ} {M : ℕ} (hB : 0 ≤ B)
    (hbnd : ∀ i ≤ M, ‖primeLogPrefix i θ‖ ≤ B) (N : ℕ) (hN : N ≤ M) :
    ‖primePrefix N θ‖ ≤ (Real.log 2)⁻¹*B := by
  let f (i : ℕ) := (Real.log ((i+2:ℕ):ℝ))⁻¹
  let g (i : ℕ) : ℂ := if (i+2).Prime then ((Real.log ((i+2:ℕ):ℝ)):ℂ)*osc (((i+2:ℕ):ℝ)*θ) else 0
  have hp (i : ℕ) : 0 < Real.log ((i+2:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1 < i+2 by omega))
  have hf : Antitone f := by
    intro i j hij
    apply inv_anti₀ (hp i)
    apply Real.log_le_log (by positivity); exact_mod_cast Nat.add_le_add_right hij 2
  rcases N with _ | k
  · simp [primePrefix]; exact mul_nonneg (by positivity) hB
  have hh (i : ℕ) : f i • g i = if (i+2).Prime then osc (((i+2:ℕ):ℝ)*θ) else 0 := by
    dsimp [f,g]; split_ifs
    · rw [Complex.ofReal_inv,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (hp i).ne')]
    · simp
  rw [primePrefix,sum_primes_shift]; simp_rw [← hh]
  have hb := abel_antitone f g k hf (fun i ↦ inv_nonneg.mpr (hp i).le)
    hB (by
      intro i hi
      have hh := hbnd (i+1) (by omega)
      simpa only [primeLogPrefix,sum_primes_shift,g] using hh)
  simpa only [f,Nat.zero_add,Nat.cast_ofNat,mul_assoc] using hb

theorem unweighted_prime_cancellation {K₀ : ℝ} (hK₀ : 0 ≤ K₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ θ : ℝ, HarmonicBound θ (K₀*base Z^30) →
      ∀ N : ℕ, N ≤ 2*Z → ‖primePrefix N θ‖ ≤ C*base Z^9960 := by
  obtain ⟨C,hC,h⟩ := weighted_prime_cancellation hK₀
  refine ⟨(Real.log 2)⁻¹*C,by positivity,?_⟩
  filter_upwards [h] with Z hZ
  intro θ hθ N hN
  simpa only [mul_assoc] using primePrefix_of_log_bound (by positivity : 0 ≤ C*base Z^9960)
    (hZ θ hθ) N hN

/-- All four residue shifts are evaluated at the same cutoff. This bound is
for the individual algebraic frequencies of the fixed-risk argument. -/
theorem disk_phase_prime_bound (a : ℕ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ m n : ℕ, Real.sqrt m ≤ smallRadius Z →
      Real.sqrt n ≤ smallRadius Z → ¬IsSquare (a*m) → ∀ α : ℝ,
      (α=Census.lambda a m+Census.lambda a n ∨ (m ≠ n ∧ α=Census.lambda a m-Census.lambda a n)) →
      ∀ N : ℕ, N ≤ 2*Z → ‖residuePrefix N α‖ ≤ C*base Z^9960 := by
  let A := 1+4*Real.sqrt a
  let K := 128*A^3
  have hK : 0 ≤ K := by dsimp [K,A]; positivity
  obtain ⟨C,hC,h⟩ := unweighted_prime_cancellation hK
  refine ⟨C,hC,?_⟩
  filter_upwards [h,base_atTop.eventually_ge_atTop 2] with Z hZ ht
  intro m n hm hn hi α hα N hN
  let t := base Z
  have ht' : 1 ≤ t := by change 2 ≤ t at ht; linarith
  have hB : 1 ≤ (smallRadius Z:ℝ) := by
    exact_mod_cast (Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_pow₀ ht' (n := 5))) : 1 ≤ smallRadius Z)
  have hu : (smallRadius Z:ℝ) ≤ t^5 := Nat.floor_le (by positivity)
  have hj (j : ℕ) : HarmonicBound (α+j/4) (K*t^30) := by
    intro k hk l r
    have hh := low_frequency_harmonic ha hB hm hn hi hα (j:ℤ) hk l r
    push_cast at hh
    apply hh.trans
    have hpow : t^15 ≤ t^30 := pow_le_pow_right₀ ht' (by decide)
    calc
      _ ≤ 128*(A*t^5)^3*(k:ℝ)^3 := by dsimp [A]; gcongr
      _ = K*t^15*(k:ℝ)^3 := by dsimp [K]; ring
      _ ≤ _ := by gcongr
  rw [residuePrefix_four,norm_div]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ range 4, C*t^9960 := by
      apply sum_le_sum; intro j _
      rw [norm_mul,osc_norm,one_mul]; exact hZ _ (hj j) N hN
    _ = _ := by simp; ring

end CommonPrime.PrimeSum
