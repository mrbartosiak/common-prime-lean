module

public import CommonPrime.RectangleSandwich
public import CommonPrime.FiniteSampleLaw
public import CommonPrime.MarginalDecay
public import CommonPrime.DyadicPrefixTail

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Set Finset
open scoped Classical

theorem fullValue_cont (a H : ℕ) : Continuous (fullValue a H) :=
  continuous_const.add (continuous_finsetSum _ (fun j _ ↦ (termMap a (j+1)).continuous))

theorem reading_measurable (a : ℕ) : Measurable (W a) :=
  measurable_const.add (Lp.stronglyMeasurable _).measurable

private theorem event_fn {Ω : Type} [MeasurableSpace Ω] (S : Set Ω) :
    (fun ω ↦ eventValue (ω ∈ S)) = S.indicator (fun _ ↦ (1:ℝ)) := by
  funext ω; by_cases h : ω ∈ S <;> simp [eventValue,h]

theorem event_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (S : Set Ω)
    (hS : MeasurableSet S) : (∫ ω, eventValue (ω ∈ S) ∂μ) = μ.real S := by
  rw [event_fn,integral_indicator hS]; simp

theorem event_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (S : Set Ω) (hS : MeasurableSet S) : Integrable (fun ω ↦ eventValue (ω ∈ S)) μ := by
  rw [event_fn]; exact (integrable_const _).indicator hS

private theorem ramp_cont (b : FaceEndpoint) (k r : ℝ) : Continuous (faceRamp b k r) := by
  rcases b with _ | ⟨t,c⟩
  · exact continuous_const
  · change Continuous (fun x : ℝ ↦ max (min (k+(t-x)/r) 1) 0)
    fun_prop

theorem rectangleRamp_cont {d : ℕ} (R : Fin d → AxisInterval) (k r : ℝ) :
    Continuous (rectangleRamp R k r) :=
  continuous_finsetProd _ (fun i _ ↦
    ((ramp_cont ((R i).lower |> reflectFace) k r).comp (continuous_apply i).neg).mul
      ((ramp_cont (R i).upper k r).comp (continuous_apply i)))

theorem rectangleRamp_integrable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ} (R : Fin d → AxisInterval) (k r : ℝ) {z : Ω → Fin d → ℝ} (hz : Measurable z) :
    Integrable (fun ω ↦ rectangleRamp R k r (z ω)) μ := by
  apply (integrable_const (1:ℝ)).mono' (((rectangleRamp_cont R k r).measurable.comp hz).aestronglyMeasurable)
  exact ae_of_all _ (fun ω ↦ by
    change ‖rectangleRamp R k r (z ω)‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (rectangleRamp_bounds ..).1]
    exact (rectangleRamp_bounds ..).2)

/-- A signed comparison of rectangle probabilities, including empirical
atoms on the faces. Only the model contributes a face penalty. -/
theorem rectangle_comparison {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d : ℕ} (R : Fin d → AxisInterval) {r : ℝ} (hr : 0<r)
    (X Z : Ω → Fin d → ℝ) (Y U : Ξ → Fin d → ℝ)
    (hX : Measurable X) (hZ : Measurable Z) (hY : Measurable Y) (hU : Measurable U)
    (ex : Integrable (fun ω ↦ tailPenalty r (X ω) (Z ω)) μ)
    (ey : Integrable (fun ω ↦ tailPenalty r (Y ω) (U ω)) ν)
    (ef : Integrable (fun ω ↦ facePenalty R r (Y ω)) ν)
    {D : ℝ} (htest : ∀ k ∈ ({-1,2}:Finset ℝ),
      |(∫ ω, rectangleRamp R k r (Z ω) ∂μ) - ∫ ω, rectangleRamp R k r (U ω) ∂ν| ≤ D) :
    |μ.real (X ⁻¹' rectangleSet R)-ν.real (Y ⁻¹' rectangleSet R)| ≤ D +
      (∫ ω, tailPenalty r (X ω) (Z ω) ∂μ)+(∫ ω, tailPenalty r (Y ω) (U ω) ∂ν)+
      (∫ ω, facePenalty R r (Y ω) ∂ν) := by
  let A (ω : Ω) := eventValue (X ω ∈ rectangleSet R)
  let B (ω : Ξ) := eventValue (Y ω ∈ rectangleSet R)
  have ia : Integrable A μ := event_integrable _ ((measurable_rectangleSet R).preimage hX)
  have ib : Integrable B ν := event_integrable _ ((measurable_rectangleSet R).preimage hY)
  have aeq : μ.real (X ⁻¹' rectangleSet R) = ∫ ω, A ω ∂μ :=
    (event_integral _ ((measurable_rectangleSet R).preimage hX)).symm
  have beq : ν.real (Y ⁻¹' rectangleSet R) = ∫ ω, B ω ∂ν :=
    (event_integral _ ((measurable_rectangleSet R).preimage hY)).symm
  let S k := ∫ ω, rectangleRamp R k r (Z ω) ∂μ
  let M k := ∫ ω, rectangleRamp R k r (U ω) ∂ν
  have sx := rectangleRamp_integrable (μ := μ) R 2 r hZ
  have sn := rectangleRamp_integrable (μ := μ) R (-1) r hZ
  have upper := integral_mono ia (sx.add ex)
    (fun ω ↦ (rectangle_ramp_sandwich R hr (X ω) (Z ω)).1)
  have lower := integral_mono sn (ia.add ex)
    (fun ω ↦ (rectangle_ramp_sandwich R hr (X ω) (Z ω)).2)
  simp only [Pi.add_apply] at upper lower
  rw [integral_add sx ex] at upper
  rw [integral_add ia ex] at lower
  have model (k : ℝ) (hk : -1 ≤ k ∧ k ≤ 2) :
      |M k-(∫ ω, B ω ∂ν)| ≤ (∫ ω, tailPenalty r (Y ω) (U ω) ∂ν)+(∫ ω, facePenalty R r (Y ω) ∂ν) := by
    have m := rectangleRamp_integrable (μ := ν) R k r hU
    rw [← integral_add ey ef]
    dsimp only [M]; rw [← integral_sub m ib]
    apply abs_integral_le_integral_abs.trans
    exact integral_mono (m.sub ib).abs (ey.add ef) (fun ω ↦ rectangle_ramp_model R hr hk (Y ω) (U ω))
  rw [aeq,beq,abs_le]
  have hi := (abs_le.mp (htest 2 (by simp))).2
  have lo := (abs_le.mp (htest (-1) (by simp))).1
  have pos := (abs_le.mp (model 2 (by norm_num))).2
  have neg := (abs_le.mp (model (-1) (by norm_num))).1
  dsimp only [M,S] at *
  constructor <;> linarith

end CommonPrime
