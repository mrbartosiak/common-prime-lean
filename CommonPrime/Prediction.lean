module

public import CommonPrime.Model
public import CommonPrime.Conditioning

@[expose] public section
noncomputable section
namespace CommonPrime
open MeasureTheory Filter Set
open scoped Topology Real

theorem centered_mean_zero {a : ℕ} (ha : 0 < a) : ∫ u, centered a u ∂phaseLaw = 0 := by
  have hc : inner ℝ oneL (centered a) = 0 := by
    change innerSL ℝ oneL (∑' i : ℕ, mode a (i+1)) = 0
    rw [ContinuousLinearMap.map_tsum _ (mode_summable ha)]
    suffices h : ∀ i : ℕ, innerSL ℝ oneL (mode a (i+1)) = 0 by simp [h]
    intro i
    change inner ℝ (ContinuousMap.toLp 2 phaseLaw ℝ (1 : C(Phases,ℝ)))
      (ContinuousMap.toLp 2 phaseLaw ℝ (termMap a (i+1))) = 0
    rw [ContinuousMap.inner_toLp]; simpa [termMap] using term_mean (n := i+1) ha (by omega)
  rw [MeasureTheory.L2.inner_def] at hc
  rw [← hc]
  apply integral_congr_ae
  filter_upwards [(1 : C(Phases,ℝ)).coeFn_toLp (p := 2) (𝕜 := ℝ) phaseLaw] with u hu
  change (oneL u) = 1 at hu
  simp [hu]

theorem W_mean {a : ℕ} (ha : 0 < a) : ∫ u, W a u ∂phaseLaw = mean a := by
  unfold W
  rw [integral_add (integrable_const _) ((Lp.memLp (centered a)).integrable (by norm_num)),
    centered_mean_zero ha,integral_const]; simp

/-- An empty finite list still observes Y. A list entry j denotes scale 2*(j+1). -/
def observations {d : ℕ} (J : Fin d → ℕ) (u : Phases) : ℝ × (Fin d → ℝ) :=
  (centered 2 u, fun i ↦ W (2*(J i+1)) u)
abbrev observed {d : ℕ} (J : Fin d → ℕ) := MeasurableSpace.comap (observations J) inferInstance

theorem observations_measurable {d : ℕ} (J : Fin d → ℕ) : Measurable (observations J) :=
  (Lp.stronglyMeasurable (centered 2)).measurable.prodMk (Measurable.of_eval fun _i ↦
    measurable_const.add (Lp.stronglyMeasurable (centered _)).measurable)

theorem observations_shift {d : ℕ} (J : Fin d → ℕ) :
    observations J ∘ shift =ᵐ[phaseLaw] observations J := by
  filter_upwards [even_centered_shift 1 (by decide), ae_all_iff.mpr
    (fun i ↦ even_centered_shift (J i+1) (by omega))] with u hY hJ
  apply Prod.ext hY
  funext i; exact congrArg (mean _ + ·) (hJ i)

private theorem signal_observed {d : ℕ} (J : Fin d → ℕ) : Measurable[observed J] signal :=
  measurable_const.mul (measurable_fst.comp (Measurable.of_comap_le le_rfl :
    Measurable[observed J] (observations J)))

theorem signal_memLp : MemLp signal 2 phaseLaw := (Lp.memLp (centered 2)).const_mul b
theorem residual_memLp : MemLp residual 2 phaseLaw := (Lp.memLp (centered 1)).sub signal_memLp

private theorem target_split : residual + signal = ⇑(centered 1) := by
  funext u; simp [residual]

/-- Theorem 1 for the common-phase disk model. -/
theorem model_conditional_mean {d : ℕ} (J : Fin d → ℕ) :
    phaseLaw[⇑(centered 1) | observed J] =ᵐ[phaseLaw] signal := by
  rw [← target_split]
  exact conditional_mean shift_preserves (observations_measurable J)
    (observations_shift J) (residual_memLp.integrable (by norm_num)) residual_shift
    (signal_observed J) (signal_memLp.integrable (by norm_num))

/-- The conditional CDF and its reflection agree at every rational endpoint simultaneously. -/
theorem model_conditional_symmetry {d : ℕ} (J : Fin d → ℕ) :
    ∀ᵐ u ∂phaseLaw, ∀ q : ℚ, phaseLaw[below q residual | observed J] u =
      phaseLaw[below q (-residual) | observed J] u := by
  apply conditional_symmetry shift_preserves (observations_measurable J) (observations_shift J)
    _ residual_shift
  exact (Lp.stronglyMeasurable (centered 1)).measurable.sub
    (measurable_const.mul (Lp.stronglyMeasurable (centered 2)).measurable)

/-- Exact excess risk for any square-integrable predictor of the indicated readings. -/
theorem model_prediction_loss {d : ℕ} (J : Fin d → ℕ) {g : Phases → ℝ}
    (hg : Measurable[observed J] g) (hi : MemLp g 2 phaseLaw) :
    ∫ u, (centered 1 u - g u)^2 ∂phaseLaw =
      (∫ u, residual u^2 ∂phaseLaw) + ∫ u, (signal u - g u)^2 ∂phaseLaw := by
  simpa only [residual, sub_add_cancel] using prediction_loss shift_preserves (observations_shift J)
    residual_memLp residual_shift (signal_observed J) hg signal_memLp hi

end CommonPrime
