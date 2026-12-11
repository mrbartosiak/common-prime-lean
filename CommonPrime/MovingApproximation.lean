module

public import CommonPrime.Truncation
public import CommonPrime.DyadicTransfer
public import CommonPrime.BlockAggregation

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Filter Finset
open scoped Topology

/-- Mean-square approximation of the closed disk by its moving prefix on
the actual residue-three prime samples. -/
def MovingApproximation (a : ℕ) : Prop :=
  Tendsto (fun Z ↦ dyadicSquare Z (fun p ↦ diskError a p-diskPrefix a (movingCutoff p^2) p))
    atTop (𝓝 0)

theorem dyadicSquare_nonneg (Z : ℕ) (f : ℕ → ℝ) : 0 ≤ dyadicSquare Z f := by
  unfold dyadicSquare; positivity

theorem dyadicSquare_le_of_abs {Z : ℕ} {f : ℕ → ℝ} {b : ℝ} (_hb : 0 ≤ b)
    (h : ∀ p ∈ dyadicPrimes3 Z, |f p| ≤ b) : dyadicSquare Z f ≤ b^2 := by
  let V := dyadicPrimes3 Z
  by_cases hv : V.card=0
  · change (∑ p ∈ V, f p^2)/(V.card:ℝ) ≤ b^2; simp [hv,sq_nonneg]
  have hp : 0 < (V.card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hv
  apply (div_le_iff₀ hp).mpr
  calc
    _ ≤ ∑ _ ∈ V, b^2 := by
      apply sum_le_sum; intro p hmem
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f p)) (h p hmem) 2
    _ = _ := by simp [mul_comm]

theorem movingApproximation_of_popov (h : PopovInput) {a : ℕ} (ha : 0 < a) : MovingApproximation a := by
  obtain ⟨B,hB,he⟩ := pointtail_of_popov h ha
  let q (Z : ℕ) := B*((Z:ℝ)^(-(3/16:ℝ))+(Z:ℝ)^(-(29/64:ℝ)))
  have ht : Tendsto q atTop (𝓝 0) := by
    have h₁ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/16)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have h₂ := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<29/64)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [q,Function.comp_def] using (h₁.add h₂).const_mul B
  apply squeeze_zero' (Eventually.of_forall fun Z ↦ dyadicSquare_nonneg Z _) _ (by simpa using ht.pow 2)
  filter_upwards [eventually_ge_atTop 3] with Z hz
  apply dyadicSquare_le_of_abs (by dsimp [q]; positivity)
  intro p hmem
  have hp := (mem_Ioc.mp (mem_dyadicPrimes3.mp hmem).1).1
  apply (he p (by omega)).trans
  have hp' : (Z:ℝ) ≤ p := by exact_mod_cast hp.le
  have hz' : (0:ℝ) < Z := by exact_mod_cast (show 0<Z by omega)
  apply mul_le_mul_of_nonneg_left _ hB
  apply add_le_add <;> apply Real.rpow_le_rpow_of_nonpos hz' hp' <;> norm_num

theorem weight_tail_uniform {ε : ℝ} (hε : 0 < ε) : ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, H ≤ M →
    ∑ n ∈ Ioc H M, weight n^2 < ε := by
  have ht := weight_energy.hasSum.tendsto_sum_nat
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop N] with H hH
  intro M hM
  have eq : Ioc H M = Ico (H+1) (M+1) := by ext n; simp
  rw [eq,sum_Ico_eq_sub _ (by omega)]
  have he := dist_triangle (∑ i ∈ range (M+1), weight i^2) (∑' i : ℕ, weight i^2)
    (∑ i ∈ range (H+1), weight i^2)
  rw [dist_comm (∑' i : ℕ, weight i^2)] at he
  rw [Real.dist_eq] at he
  linarith only [le_abs_self ((∑ i ∈ range (M+1), weight i^2)-(∑ i ∈ range (H+1), weight i^2)),
    he,hN (M+1) (by omega),hN (H+1) (by omega)]

end CommonPrime
