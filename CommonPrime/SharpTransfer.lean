module

public import CommonPrime.LowerBlock
public import CommonPrime.MovingApproximation

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset Filter PrimeSum
open scoped Topology

theorem dyadicSquare_smul (Z : ℕ) (k : ℝ) (f : ℕ → ℝ) :
    dyadicSquare Z (fun p ↦ k*f p) = k^2*dyadicSquare Z f := by
  simp [dyadicSquare,mul_pow,← mul_sum,mul_div_assoc]

theorem dyadic_four (Z : ℕ) (f g h k : ℕ → ℝ) :
    dyadicSquare Z (fun p ↦ f p+g p+h p+k p) ≤
      4*(dyadicSquare Z f+dyadicSquare Z g+dyadicSquare Z h+dyadicSquare Z k) := by
  unfold dyadicSquare
  simp only [← add_div,← mul_div_assoc, mul_sum, ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum; intro p _
  nlinarith only [sq_nonneg (f p-g p),sq_nonneg (f p-h p),sq_nonneg (f p-k p),
    sq_nonneg (g p-h p),sq_nonneg (g p-k p),sq_nonneg (h p-k p)]

theorem sharpTail_of_movingApproximation {a : ℕ} (ha : 0 < a) (hm : MovingApproximation a) :
    SharpTail a := by
  obtain ⟨U,hU,hu⟩ := smallUpper_bound a ha
  obtain ⟨L,hL,hl⟩ := lowCentered_bound a ha
  have htU : Tendsto (fun Z ↦ U/base Z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop base_atTop
  have htL : Tendsto (fun Z ↦ L/base Z^19) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 19 ≠ 0)).comp base_atTop)
  intro ε hε
  let δ := ε^2/100
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hπ : 0 < Real.pi^2 := by positivity
  filter_upwards [coherent_tail_uniform ha (Real.sqrt_pos.mpr hδ),weight_tail_uniform hδ] with H hco hwt
  have hd : ∀ᶠ Z : ℕ in atTop, dyadicSquare Z (fun p ↦ diskError a p-diskPrefix a H p) ≤ 20*δ := by
    filter_upwards [hm.eventually (Iio_mem_nhds hδ),hu,hl,htU.eventually (Iio_mem_nhds (mul_pos hπ hδ)),
      htL.eventually (Iio_mem_nhds hδ),smallRadius_bounds,smallRadius_atTop.eventually_ge_atTop H] with Z hM hup hlo hUr hLr hB hH
    have hHr : H ≤ smallRadius Z^2 := hH.trans (Nat.le_self_pow (by decide) _)
    let m (p : ℕ) := movingCutoff p^2
    let e (p : ℕ) := diskError a p-diskPrefix a (m p) p
    let g (p : ℕ) := meanPrefix a (m p)-meanPrefix a H
    have hg : dyadicSquare Z g ≤ δ := by
      rw [← Real.sq_sqrt hδ.le]
      apply dyadicSquare_le_of_abs (Real.sqrt_nonneg _)
      intro p hp
      have hh := (mem_Ioc.mp (mem_dyadicPrimes3.mp hp).1).1
      apply (hco (m p) _).le
      exact hHr.trans (Nat.pow_le_pow_left (hB.2.2.trans (movingCutoff_mono hh.le)) 2)
    have heq : (fun p ↦ diskError a p-diskPrefix a H p) =
        (fun p ↦ e p+g p+smallUpper a Z p+lowCentered a H Z p) := by
      funext p; simp only [e,g,m,smallUpper,lowCentered,diskPrefix,fullValue]; ring
    rw [heq]
    apply (dyadic_four ..).trans
    rw [dyadicSquare_smul] at hup
    have hu' : dyadicSquare Z (smallUpper a Z) ≤ δ := by
      apply le_of_mul_le_mul_left _ hπ
      exact hup.trans (le_of_lt (show U/base Z < Real.pi^2*δ from hUr))
    have hl' := hlo H hHr
    change dyadicSquare Z e < δ at hM
    change L/base Z^19 < δ at hLr
    linarith only [hM,hg,hu',hl',hwt (smallRadius Z^2) hHr,hLr]
  have hs : ∀ᶠ Z : ℕ in atTop, ∑ p ∈ dyadicPrimes3 Z, (diskError a p-diskPrefix a H p)^2 ≤
      (20*δ)*(dyadicPrimes3 Z).card := by
    filter_upwards [hd] with Z hZ
    by_cases hz : (dyadicPrimes3 Z).card=0
    · simp [card_eq_zero.mp hz]
    exact (div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hz : (0:ℝ)<(dyadicPrimes3 Z).card)).mp hZ
  filter_upwards [dyadic_to_cumulative _ (fun p ↦ sq_nonneg (diskError a p-diskPrefix a H p))
    (by positivity) hs hδ] with T hT
  rw [← sample_sq] at hT
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  dsimp [δ] at hT
  linarith only [hT,sq_pos_of_pos hε]

theorem sharpTail_of_popov {a : ℕ} (ha : 0 < a) (h : PopovInput) : SharpTail a :=
  sharpTail_of_movingApproximation ha (movingApproximation_of_popov h ha)

end CommonPrime
