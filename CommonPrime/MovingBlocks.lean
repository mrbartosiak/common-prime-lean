module

public import CommonPrime.UpperBlock
public import CommonPrime.BlockWeights
public import CommonPrime.PrimeBlocks

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset Filter Census
open scoped Real Topology

/-- Appendix A.4, one moving irrational block. The all-integer bound retains
the log-cubed diagonal and the log of the multiplier range off the diagonal. -/
theorem blockMajorant_integer_estimate (a : ℕ) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : ℕ) (K : ℝ), 1 ≤ K →
      blockMajorant a Z K ≤
        (Z:ℝ)*(64*(1+Real.log (4*K^2))^3/K) + (2*(Nat.log 2 Z : ℝ)+3)*(C*K^(1+η)) := by
  obtain ⟨C,hC,h⟩ := blockMajorant_census_bound a ha hη
  refine ⟨C+9604,by positivity,?_⟩; intro Z K hK
  have he := block_weight_energy a hK
  have hm := block_weight_mass_sq a hK
  have hk : K ≤ K^(1+η) := by
    calc
      K = K^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hK (by linarith)
  have hl : 1 ≤ 2*(Nat.log 2 Z:ℝ)+3 := by linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 Z)]
  have hp := mul_le_mul_of_nonneg_right hl (show 0 ≤ K^(1+η) by positivity)
  have hh := h Z K hK
  dsimp only at hh
  nlinarith only [hh,mul_le_mul_of_nonneg_left he (Nat.cast_nonneg Z),hm,hk,hp]

theorem upperBlock_integer_estimate (a : ℕ) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : ℕ) (K : ℝ), 1 ≤ K →
      ∑ v ∈ Ioc Z (2*Z), (Real.pi*upperBlock a K v)^2 ≤
        (Z:ℝ)*(64*(1+Real.log (4*K^2))^3/K) + (2*(Nat.log 2 Z : ℝ)+3)*(C*K^(1+η)) := by
  obtain ⟨C,hC,h⟩ := blockMajorant_integer_estimate a ha hη
  exact ⟨C,hC,fun Z K hK ↦ (upperBlock_gram a Z K).trans (h Z K hK)⟩

/-- Restriction costs only the dyadic sample-size factor. This is the actual
residue-three sample, so the bound applies without an extra progression hypothesis. -/
theorem blockMajorant_prime_estimate (a : ℕ) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ K : ℝ, 1 ≤ K → ∀ f : ℕ → ℝ,
      (∑ v ∈ Ioc Z (2*Z), f v^2) ≤ blockMajorant a Z K →
      (∑ p ∈ dyadicPrimes3 Z, f p^2)/(dyadicPrimes3 Z).card ≤
        10*Real.log Z*((64*(1+Real.log (4*K^2))^3/K) +
          (2*(Nat.log 2 Z:ℝ)+3)*(C*K^(1+η))/Z) := by
  obtain ⟨C,hC,h⟩ := blockMajorant_integer_estimate a ha hη
  refine ⟨C,hC,?_⟩
  filter_upwards [dyadic_prime_count_bounds,eventually_ge_atTop 2] with Z hZ h₂
  intro K hK f hf
  have hz : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hl := Real.log_pos (show (1:ℝ) < Z by exact_mod_cast (show 1 < Z by omega))
  have hd : (0:ℝ) < (dyadicPrimes3 Z).card := by
    by_contra! hle
    have := le_antisymm hle (Nat.cast_nonneg _)
    rw [this] at hZ; simp at hZ; linarith
  have hs : dyadicPrimes3 Z ⊆ Ioc Z (2*Z) := fun _ h ↦ (mem_dyadicPrimes3.mp h).1
  have hb := (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ ↦ sq_nonneg (f p))).trans (hf.trans (h Z K hK))
  let A := 64*(1+Real.log (4*K^2))^3/K
  let B := (2*(Nat.log 2 Z:ℝ)+3)*(C*K^(1+η))
  have hln : 0 ≤ Real.log (4*K^2) := Real.log_nonneg (by nlinarith [sq_nonneg (K-1)])
  have hAB : 0 ≤ A+B/Z := by dsimp [A,B]; positivity
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ (Z:ℝ)*A+B := hb
    _ = (Z:ℝ)*(A+B/Z) := by field_simp
    _ ≤ (10*(dyadicPrimes3 Z).card*Real.log Z)*(A+B/Z) :=
      mul_le_mul_of_nonneg_right hZ.1 hAB
    _ = _ := by dsimp only [A,B]; ring

theorem upperBlock_prime_estimate (a : ℕ) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ K : ℝ, 1 ≤ K →
      (∑ p ∈ dyadicPrimes3 Z, (Real.pi*upperBlock a K p)^2)/(dyadicPrimes3 Z).card ≤
        10*Real.log Z*((64*(1+Real.log (4*K^2))^3/K) +
          (2*(Nat.log 2 Z:ℝ)+3)*(C*K^(1+η))/Z) := by
  obtain ⟨C,hC,h⟩ := blockMajorant_prime_estimate a ha hη
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with Z hZ
  exact fun K hK ↦ hZ K hK _ (upperBlock_gram a Z K)

end CommonPrime
