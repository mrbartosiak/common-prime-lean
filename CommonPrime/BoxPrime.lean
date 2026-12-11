module

public import CommonPrime.BoxVaughan
public import CommonPrime.PrimeCancellation

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open Real Finset Filter ArithmeticFunction
open scoped ArithmeticFunction Topology

/-- Uniform in the nonzero integer frequency and in both endpoints of a
dyadic interval. The bound includes the four shifts of the prime projector. -/
theorem box_residue_prefix (s : Finset ℕ) (hs : ∀ c ∈ s, 1 < c ∧ Squarefree c)
    (v : s → ℤ) (hv : ∃ c, v c ≠ 0) {R Z : ℕ} (hR : 10 ≤ R)
    (hV : radicalHeight v ≤ R) (hL : 1+Real.log (4*(Z:ℝ)) ≤ R)
    (hG : (Nat.log 2 (2*Z):ℝ)+1 ≤ R)
    (hZ : (R:ℝ)^(6100*(Module.finrank ℚ (radicalField s))^2) ≤ Z)
    (N : ℕ) (hN : N ≤ 2*Z) :
    ‖residuePrefix N (radicalFrequency v)‖ ≤ (Real.log 2)⁻¹*(18*(Z:ℝ)/(R:ℝ)^10) := by
  let D := Module.finrank ℚ (radicalField s)
  have Dpos : 0 < D := Module.finrank_pos
  have R1 : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have R0 : (0:ℝ) < R := by linarith
  have z0 := Nat.cast_nonneg (α := ℝ) Z
  have rz : (R:ℝ)^11 ≤ Real.sqrt Z := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [← pow_mul,Real.sq_sqrt z0]
    exact (pow_le_pow_right₀ R1 (show 11*2 ≤ 6100*D^2 by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) D])).trans hZ
  have weighted (j : ℕ) (n : ℕ) (hn : n ≤ 2*Z) :
      ‖primeLogPrefix n (radicalFrequency v+j/4)‖ ≤ 18*(Z:ℝ)/(R:ℝ)^10 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · simp [primeLogPrefix]; positivity
    have hn' : (n:ℝ) ≤ 2*Z := by exact_mod_cast hn
    have hl := Real.log_le_log (by positivity : 0 < 2*(n:ℝ))
      (show 2*(n:ℝ) ≤ 4*Z by linarith)
    have hnlog := Nat.log_mono_right (b := 2) hn
    have hh := box_mangoldt_bound s hs v hv (j:ℤ) R Z n hR hV hn0 hn
      (by linarith) ((add_le_add_left (Nat.cast_le.mpr hnlog : (Nat.log 2 n:ℝ) ≤ _) 1).trans hG) hZ
    push_cast at hh
    let θ := radicalFrequency v+(j:ℝ)/4
    have he := proper_powers_error n hn0 θ
    change ‖expPrefix n Λ θ-primeLogPrefix n θ‖ ≤ _ at he
    have tri := norm_sub_le (expPrefix n Λ θ) (expPrefix n Λ θ-primeLogPrefix n θ)
    rw [sub_sub_cancel] at tri
    have hnlog' : Real.log n ≤ R := by
      have := Real.log_le_log (by positivity : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ 2*n)
      linarith
    have hsqrt : Real.sqrt n ≤ 2*Real.sqrt Z := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      nlinarith only [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n),Real.sq_sqrt z0,hn',z0]
    apply tri.trans ((add_le_add hh he).trans ?_)
    have bound : 2*Real.sqrt n*Real.log n ≤ 4*(Z:ℝ)/(R:ℝ)^10 := by
      calc
        _ ≤ 2*(2*Real.sqrt Z)*R := by gcongr
        _ ≤ _ := by
          rw [le_div_iff₀ (by positivity)]
          have hh := mul_le_mul_of_nonneg_left rz (Real.sqrt_nonneg (Z:ℝ))
          rw [pow_succ'] at hh
          nlinarith only [hh,Real.sq_sqrt z0]
    calc
      _ ≤ 14*(Z:ℝ)/(R:ℝ)^10+4*(Z:ℝ)/(R:ℝ)^10 := add_le_add_right bound _
      _ = _ := by ring
  rw [residuePrefix_four,norm_div]
  norm_num only [Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<4)).mpr
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ range 4, (Real.log 2)⁻¹*(18*(Z:ℝ)/(R:ℝ)^10) := by
      apply sum_le_sum; intro j _
      rw [norm_mul,osc_norm,one_mul]
      exact primePrefix_of_log_bound (by positivity) (weighted j) N hN
    _ = _ := by simp; ring

/-- Normalized cancellation for the actual common residue-three prime. -/
theorem box_dyadic_prime : ∀ᶠ Z : ℕ in atTop,
    ∀ (s : Finset ℕ) (_ : ∀ c ∈ s, 1 < c ∧ Squarefree c) (v : s → ℤ) (_ : ∃ c, v c ≠ 0)
      (R : ℕ), 10 ≤ R → radicalHeight v ≤ R → 1+Real.log (4*(Z:ℝ)) ≤ R →
      (Nat.log 2 (2*Z):ℝ)+1 ≤ R → (R:ℝ)^(6100*(Module.finrank ℚ (radicalField s))^2) ≤ Z →
      ‖(∑ p ∈ dyadicPrimes3 Z, osc (p*radicalFrequency v))/((dyadicPrimes3 Z).card:ℂ)‖ ≤
        (360*(Real.log 2)⁻¹)/(R:ℝ)^9 := by
  filter_upwards [dyadic_prime_count_bounds,eventually_ge_atTop 2] with Z hcnt hz
  intro s hs v hv R hR hV hL hG hZ
  have h := box_residue_prefix s hs v hv hR hV hL hG hZ
  have R0 : (0:ℝ) < R := by exact_mod_cast (show 0<R by omega)
  have Z0 : (0:ℝ) < Z := by exact_mod_cast (show 0<Z by omega)
  have cpos : (0:ℝ) < (dyadicPrimes3 Z).card := by
    by_contra! hzero
    have he := le_antisymm hzero (Nat.cast_nonneg _)
    have := hcnt.1; rw [he] at this; linarith
  have hl : Real.log Z ≤ R := by
    have := Real.log_le_log Z0 (by linarith : (Z:ℝ) ≤ 4*Z)
    linarith
  have split : (∑ p ∈ dyadicPrimes3 Z, osc (p*radicalFrequency v)) =
      residuePrefix (2*Z) (radicalFrequency v)-residuePrefix Z (radicalFrequency v) := by
    apply eq_sub_of_add_eq
    exact sum_sdiff (primes3_mono (by omega))
  rw [split,norm_div,Complex.norm_natCast,div_le_iff₀ cpos]
  apply (norm_sub_le ..).trans ((add_le_add (h _ le_rfl) (h _ (by omega))).trans ?_)
  have hc := hcnt.1.trans (mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ 10*(dyadicPrimes3 Z).card))
  field_simp [R0.ne']
  nlinarith only [hc]

end CommonPrime.PrimeSum
