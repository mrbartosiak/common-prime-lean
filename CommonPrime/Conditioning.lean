module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
noncomputable section
namespace CommonPrime
open MeasureTheory Filter Set
variable {Ω B : Type*} [mΩ : MeasurableSpace Ω] [mB : MeasurableSpace B]
  {μ : Measure Ω} [IsFiniteMeasure μ] {T : Ω → Ω} {O : Ω → B} {D : Ω → ℝ}

omit [IsFiniteMeasure μ] in
private theorem integral_after (hT : MeasurePreserving T μ μ) {f : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) : ∫ x, f (T x) ∂μ = ∫ x, f x ∂μ := by
  have hf' : AEStronglyMeasurable f (μ.map T) := hT.map_eq.symm ▸ hf
  simpa only [hT.map_eq] using (integral_map hT.measurable.aemeasurable hf').symm

omit [IsFiniteMeasure μ] in
/-- Each observation event is invariant modulo null sets. -/
theorem observation_event {s : Set Ω} (hs : MeasurableSet[mB.comap O] s)
    (hO : O ∘ T =ᵐ[μ] O) : ∀ᵐ x ∂μ, T x ∈ s ↔ x ∈ s := by
  rcases hs with ⟨t,_,rfl⟩
  filter_upwards [hO] with x hx
  exact iff_of_eq (congrArg (· ∈ t) hx)

omit [IsFiniteMeasure μ] in
/-- Change of variables on a measured observation event. -/
theorem reflected_setIntegral (hT : MeasurePreserving T μ μ) (hOm : Measurable O)
    (hO : O ∘ T =ᵐ[μ] O) {f g : Ω → ℝ} (hf : Integrable f μ)
    (hfg : f ∘ T =ᵐ[μ] g) {s : Set Ω} (hs : MeasurableSet[mB.comap O] s) :
    ∫ x in s, f x ∂μ = ∫ x in s, g x ∂μ := by
  have hsm := (measurable_iff_comap_le.mp hOm) s hs
  rw [← integral_indicator hsm, ← integral_indicator hsm, ← integral_after hT
    (hf.indicator hsm).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [observation_event hs hO, hfg] with x hx h
  by_cases hxs : x ∈ s
  · simpa only [indicator_of_mem hxs, indicator_of_mem (hx.mpr hxs), Function.comp_apply] using h
  · simp [hxs, (not_congr hx).mpr hxs]

theorem conditional_residual_zero (hT : MeasurePreserving T μ μ) (hOm : Measurable O)
    (hO : O ∘ T =ᵐ[μ] O) (hD : Integrable D μ) (hflip : D ∘ T =ᵐ[μ] -D) :
    μ[D | mB.comap O] =ᵐ[μ] 0 := by
  symm
  apply ae_eq_condExp_of_forall_setIntegral_eq (measurable_iff_comap_le.mp hOm) hD
  · intros; exact (integrable_zero _ _ _).integrableOn
  · intro s hs _
    have h := reflected_setIntegral hT hOm hO hD hflip hs
    simp only [Pi.neg_apply, integral_neg] at h
    simp only [Pi.zero_apply, integral_zero]
    linarith
  · exact stronglyMeasurable_zero.aestronglyMeasurable

def below (q : ℚ) (f : Ω → ℝ) : Ω → ℝ := (f ⁻¹' Iic (q : ℝ)).indicator (fun _ ↦ 1)

theorem conditional_symmetry (hT : MeasurePreserving T μ μ) (hOm : Measurable O)
    (hO : O ∘ T =ᵐ[μ] O) (hD : Measurable D) (hflip : D ∘ T =ᵐ[μ] -D) :
    ∀ᵐ x ∂μ, ∀ q : ℚ, μ[below q D | mB.comap O] x = μ[below q (-D) | mB.comap O] x := by
  apply ae_all_iff.mpr
  intro q
  have hint {f : Ω → ℝ} (hf : Measurable f) : Integrable (below q f) μ :=
    (integrable_const (1 : ℝ)).indicator (hf measurableSet_Iic)
  have he : below q D ∘ T =ᵐ[μ] below q (-D) := by
    filter_upwards [hflip] with x hx
    change D (T x) = -D x at hx
    simp [below, Set.indicator, hx]
  apply ae_eq_condExp_of_forall_setIntegral_eq (measurable_iff_comap_le.mp hOm) (hint hD.neg)
  · intros; exact integrable_condExp.integrableOn
  · intro s hs _
    rw [setIntegral_condExp (measurable_iff_comap_le.mp hOm) (hint hD) hs]
    exact reflected_setIntegral hT hOm hO (hint hD) he hs
  · exact stronglyMeasurable_condExp.aestronglyMeasurable

/-- With an observed signal P, the optimal predictor of D+P is P. -/
theorem conditional_mean (hT : MeasurePreserving T μ μ) (hOm : Measurable O)
    (hO : O ∘ T =ᵐ[μ] O) (hD : Integrable D μ) (hflip : D ∘ T =ᵐ[μ] -D)
    {P : Ω → ℝ} (hP : Measurable[mB.comap O] P) (hPi : Integrable P μ) :
    μ[D + P | mB.comap O] =ᵐ[μ] P := by
  have h := condExp_add hD hPi (mB.comap O)
  rw [condExp_of_stronglyMeasurable (measurable_iff_comap_le.mp hOm) hP.stronglyMeasurable hPi] at h
  exact h.trans (by simpa using
    (conditional_residual_zero hT hOm hO hD hflip).add (EventuallyEq.refl _ P))

omit [IsFiniteMeasure μ] in
theorem prediction_loss (hT : MeasurePreserving T μ μ) (hO : O ∘ T =ᵐ[μ] O)
    (hD : MemLp D 2 μ) (hflip : D ∘ T =ᵐ[μ] -D)
    {P g : Ω → ℝ} (hP : Measurable[mB.comap O] P) (hg : Measurable[mB.comap O] g)
    (hPi : MemLp P 2 μ) (hgi : MemLp g 2 μ) :
    ∫ x, (D x + P x - g x)^2 ∂μ =
      (∫ x, (D x)^2 ∂μ) + ∫ x, (P x - g x)^2 ∂μ := by
  obtain ⟨p,_,rfl⟩ := hP.exists_eq_measurable_comp
  obtain ⟨g,_,rfl⟩ := hg.exists_eq_measurable_comp
  let e := (p ∘ O) - (g ∘ O)
  have he : MemLp e 2 μ := hPi.sub hgi
  have hiPlus : Integrable (fun x ↦ (D x + e x)^2) μ := (hD.add he).integrable_sq
  have hiMinus : Integrable (fun x ↦ (-D x + e x)^2) μ := (hD.neg.add he).integrable_sq
  have hI := integral_after hT hiPlus.aestronglyMeasurable
  have hR : (∫ x, (D x + e x)^2 ∂μ) = ∫ x, (-D x + e x)^2 ∂μ := by
    rw [← hI]; apply integral_congr_ae
    filter_upwards [hO, hflip] with x hx hd
    change O (T x) = O x at hx
    change D (T x) = -D x at hd
    simp only [e, Pi.sub_apply, Function.comp_apply, hx, hd]
  have hsum : (∫ x, (D x + e x)^2 ∂μ) + (∫ x, (-D x + e x)^2 ∂μ) =
      ((∫ x, D x^2 ∂μ) + ∫ x, e x^2 ∂μ) + ((∫ x, D x^2 ∂μ) + ∫ x, e x^2 ∂μ) := by
    have hi : Integrable (fun x ↦ D x^2 + e x^2) μ := hD.integrable_sq.add he.integrable_sq
    rw [← integral_add hiPlus hiMinus,
      ← integral_add hD.integrable_sq he.integrable_sq,
      ← integral_add hi hi]
    apply integral_congr_ae
    filter_upwards with x
    ring
  change (∫ x, (D x + (p ∘ O) x - (g ∘ O) x)^2 ∂μ) = _
  simp_rw [add_sub_assoc]
  change (∫ x, (D x + e x)^2 ∂μ) = (∫ x, D x^2 ∂μ) + ∫ x, e x^2 ∂μ
  linarith only [hR, hsum]

end CommonPrime
