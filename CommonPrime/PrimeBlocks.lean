module

public import CommonPrime.SampleSize

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset Filter
open scoped Topology

def dyadicPrimes3 (Z : ℕ) := primes3 (2*Z) \ primes3 Z

theorem primes3_mono {l r : ℕ} (h : l ≤ r) : primes3 l ⊆ primes3 r := by
  intro p hp
  obtain ⟨hl,hh⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp hl) (by omega)),hh⟩

theorem mem_dyadicPrimes3 {p Z : ℕ} :
    p ∈ dyadicPrimes3 Z ↔ p ∈ Ioc Z (2*Z) ∧ p.Prime ∧ p%4 = 3 := by
  simp only [dyadicPrimes3,primes3,mem_Ioc]
  grind

/-- Transfer a cumulative prime density to a dyadic count with explicit constants. -/
theorem dyadic_card_of_density (A : ℕ → Finset ℕ) (hmono : Monotone A)
    (hdensity : Tendsto (fun T : ℕ ↦ ((A T).card : ℝ)*Real.log T/T) atTop (𝓝 (1/2))) :
    ∀ᶠ Z : ℕ in atTop, (Z:ℝ) ≤ 10*(A (2*Z) \ A Z).card*Real.log Z ∧
      ((A (2*Z)).card:ℝ) ≤ 3*(A Z).card := by
  have good := hdensity.eventually (Ioo_mem_nhds (by norm_num : (9:ℝ)/20 < 1/2)
    (by norm_num : (1:ℝ)/2 < 11/20))
  have hg := eventually_atTop.mp good
  obtain ⟨N,hN⟩ := hg
  filter_upwards [eventually_ge_atTop (max N 8)] with Z hz
  have hn := (le_max_left N 8).trans hz
  have h8 := (le_max_right N 8).trans hz
  have h₁ := hN Z hn
  have h₂ := hN (2*Z) (by omega)
  change 9/20 < ((A Z).card:ℝ)*Real.log Z/Z ∧ _ at h₁
  change 9/20 < ((A (2*Z)).card:ℝ)*Real.log ((2*Z:ℕ):ℝ)/(2*Z:ℕ) ∧ _ at h₂
  have zpos : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hl := Real.log_pos (show (1:ℝ) < Z by exact_mod_cast (show 1 < Z by omega))
  have hlog : Real.log 2 ≤ Real.log Z /3 := by
    have hh := Real.log_le_log (by norm_num : 0 < (2:ℝ)^3) (by norm_num; exact_mod_cast h8 : (2:ℝ)^3 ≤ Z)
    rw [Real.log_pow] at hh; norm_num at hh; linarith
  have he : Real.log ((2*Z:ℕ):ℝ) = Real.log 2+Real.log Z := by
    push_cast; rw [Real.log_mul (by norm_num) zpos.ne']
  have hlo := (lt_div_iff₀ zpos).mp h₁.1
  have hhi := (div_lt_iff₀ zpos).mp h₁.2
  have hlow := (lt_div_iff₀ (by positivity)).mp h₂.1
  have hhigh := (div_lt_iff₀ (by positivity)).mp h₂.2
  rw [he] at hlow hhigh; push_cast at hlow hhigh
  have hpos : (0:ℝ) ≤ (A (2*Z)).card := Nat.cast_nonneg _
  have hs := card_le_card (hmono (show Z ≤ 2*Z by omega))
  have hcard : ((A (2*Z) \ A Z).card:ℝ) = (A (2*Z)).card-(A Z).card := by
    rw [card_sdiff_of_subset (hmono (by omega)),Nat.cast_sub hs]
  constructor
  · rw [hcard]
    nlinarith only [hlow,hhi,mul_le_mul_of_nonneg_left hlog hpos]
  · apply (le_of_mul_le_mul_right _ hl)
    nlinarith only [hhigh,hlo,mul_nonneg hpos (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

/-- The precise dyadic sampling set has enough primes for the restriction of
a nonnegative all-integer second moment. Also bound the cost of doubling a prefix. -/
theorem dyadic_prime_count_bounds : ∀ᶠ Z : ℕ in atTop,
    (Z:ℝ) ≤ 10*(dyadicPrimes3 Z).card*Real.log Z ∧
    ((primes3 (2*Z)).card:ℝ) ≤ 3*(primes3 Z).card := by
  exact dyadic_card_of_density primes3 (fun _ _ h ↦ primes3_mono h) primes3_density

end CommonPrime
