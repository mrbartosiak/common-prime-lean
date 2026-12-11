module

public import CommonPrime.BlockAggregation
public import CommonPrime.MovingBlocks

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset Filter
open scoped Real Topology

/-- Appendix A.4 after summation over dyadic blocks. B and U are the
smallest and largest starting radii. The constants are independent of J. -/
theorem blockMajorant_band_estimate (a : ℕ) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ (B : ℝ) (J : ℕ), 1 ≤ B → 0 < J →
      ∀ f : ℝ → ℕ → ℝ, (∀ K : ℝ, 1 ≤ K → (∑ v ∈ Ioc Z (2*Z), (f K v)^2) ≤ blockMajorant a Z K) →
      let U := (2:ℝ)^(J-1)*B
      dyadicSquare Z (fun p ↦ ∑ j ∈ range J, f (2^j*B) p) ≤
        32*(10*Real.log Z*(64*(1+Real.log (4*U^2))^3/B) +
          10*Real.log Z*((2*(Nat.log 2 Z:ℝ)+3)*(C*U^(1+η))/Z)) := by
  obtain ⟨C,hC,h⟩ := blockMajorant_prime_estimate a ha hη
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with Z hZ hz
  intro B J hB hJ f hf
  let U := (2:ℝ)^(J-1)*B
  have bpos : 0 < B := by linarith
  have ub : 1 ≤ U := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB
  have hz' : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hL : 0 ≤ Real.log Z := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Z by omega))
  have huL : 0 ≤ Real.log (4*U^2) := Real.log_nonneg (by nlinarith [sq_nonneg (U-1)])
  apply sum_dyadic_squares (D := 10*Real.log Z*(64*(1+Real.log (4*U^2))^3/B))
    (E := 10*Real.log Z*((2*(Nat.log 2 Z:ℝ)+3)*(C*U^(1+η))/Z)) _ _ _ (by positivity) (by positivity)
  intro j hj
  let k := J-1-j
  let K := (2:ℝ)^j*B
  have hk : 1 ≤ K := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hB
  have hpos : 0 < K := by linarith
  have he : U = K*2^k := by
    dsimp [K,U]; rw [show J-1=j+k by dsimp [k]; omega,pow_add]; ring
  have hku : K ≤ U := he ▸ le_mul_of_one_le_right hpos.le (one_le_pow₀ (by norm_num))
  have shift : U*(1/2:ℝ)^k = K := by rw [he,one_div,inv_pow]; field_simp
  have hi : 0 ≤ Real.log (4*K^2) := Real.log_nonneg (by nlinarith [sq_nonneg (K-1)])
  have hlog : Real.log (4*K^2) ≤ Real.log (4*U^2) := Real.log_le_log (by positivity) (by gcongr)
  have hd : 64*(1+Real.log (4*K^2))^3/K ≤ (64*(1+Real.log (4*U^2))^3/B)*(1/2:ℝ)^j := by
    calc
      _ ≤ 64*(1+Real.log (4*U^2))^3/K := by gcongr
      _ = _ := by dsimp [K]; rw [one_div,inv_pow]; field_simp
  have hu : K^(1+η) ≤ U^(1+η)*(1/2:ℝ)^k := by
    rw [Real.rpow_add hpos,Real.rpow_add (by linarith : 0 < U),Real.rpow_one,Real.rpow_one,
      mul_right_comm U,shift]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le hku hη.le) hpos.le
  let F := (2*(Nat.log 2 Z:ℝ)+3)*C
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hh := hZ K hk (f K) (hf K hk)
  apply hh.trans
  calc
    _ = (10*Real.log Z)*(64*(1+Real.log (4*K^2))^3/K) + (10*Real.log Z*F/Z)*K^(1+η) := by dsimp only [F]; ring
    _ ≤ (10*Real.log Z)*((64*(1+Real.log (4*U^2))^3/B)*(1/2:ℝ)^j) +
        (10*Real.log Z*F/Z)*(U^(1+η)*(1/2:ℝ)^k) :=
      add_le_add (mul_le_mul_of_nonneg_left hd (by positivity)) (mul_le_mul_of_nonneg_left hu (by positivity))
    _ = _ := by dsimp only [F,k]; ring

theorem upperBand_prime_estimate (a : ℕ) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ (B : ℝ) (J : ℕ), 1 ≤ B → 0 < J →
      let U := (2:ℝ)^(J-1)*B
      dyadicSquare Z (fun p ↦ ∑ j ∈ range J, Real.pi*upperBlock a (2^j*B) p) ≤
        32*(10*Real.log Z*(64*(1+Real.log (4*U^2))^3/B) +
          10*Real.log Z*((2*(Nat.log 2 Z:ℝ)+3)*(C*U^(1+η))/Z)) := by
  obtain ⟨C,hC,h⟩ := blockMajorant_band_estimate a ha hη
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with Z hZ
  exact fun B J hB hJ ↦ hZ B J hB hJ (fun K p ↦ Real.pi*upperBlock a K p) (fun K _ ↦ upperBlock_gram a Z K)

end CommonPrime
