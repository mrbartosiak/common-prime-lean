module

public import CommonPrime.RectangleTransfer
public import CommonPrime.CutoffSizes

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Set Finset Filter PrimeSum
open scoped Classical Topology

def faceWidth (H : ℕ) := (H:ℝ)^(-(1/8:ℝ))

theorem faceWidth_tail {H : ℕ} (hH : 0 < H) :
    (1/(H:ℝ)^(3/8:ℝ))/(faceWidth H)^2 = faceWidth H := by
  have hp : (0:ℝ)<H := by exact_mod_cast hH
  unfold faceWidth; rw [← Real.rpow_mul_natCast hp.le,one_div,← Real.rpow_neg hp.le,
    ← Real.rpow_sub hp]; norm_num

theorem faceWidth_size {H : ℕ} (hH : 0<H) : 1 ≤ (H:ℝ)*(faceWidth H)^2 := by
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hp : (0:ℝ)<H := by linarith
  unfold faceWidth
  rw [← Real.rpow_mul_natCast hp.le]
  calc
    _ ≤ (H:ℝ)^(1+(-(1/8:ℝ))*2:ℝ) := Real.one_le_rpow h1 (by norm_num)
    _ = _ := by rw [Real.rpow_add hp,Real.rpow_one]; norm_num

private theorem finite_face_event {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (h : ∀ t, μ.real {ω | |X ω-t| ≤ 4*r} ≤ C*(4*r)) (b : FaceEndpoint) :
    Integrable (fun ω ↦ eventValue (faceNear b (4*r) (X ω))) μ ∧
    (∫ ω, eventValue (faceNear b (4*r) (X ω)) ∂μ) ≤ C*(4*r) := by
  rcases b with _ | ⟨t,c⟩
  · simp [faceNear,eventValue,mul_nonneg hC (by positivity : 0 ≤ 4*r)]
  · let S := {ω | |X ω-t| ≤ 4*r}
    have mS : MeasurableSet S := measurableSet_le (continuous_abs.measurable.comp (hX.sub measurable_const)) measurable_const
    exact ⟨event_integrable S mS,(event_integral S mS).trans_le (h t)⟩

theorem family_face_penalty {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0 < a i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Fin d → AxisInterval) r, 0<r →
      Integrable (fun ω ↦ facePenalty R r (fun i ↦ W (a i) ω)) phaseLaw ∧
      (∫ ω, facePenalty R r (fun i ↦ W (a i) ω) ∂phaseLaw) ≤ C*r := by
  choose C hC hc using (fun i ↦ marginal_closed_face_bound (a i) (ha i))
  refine ⟨8*∑ i, C i,mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ hC i),?_⟩
  intro R r hr
  have h i := finite_face_event (reading_measurable (a i)) (hC i) hr (fun t ↦ hc i t (4*r) (by positivity))
  have hi i : Integrable (fun ω ↦ eventValue (faceNear (R i).lower (4*r) (W (a i) ω))+
      eventValue (faceNear (R i).upper (4*r) (W (a i) ω))) phaseLaw :=
    (h i (R i).lower).1.add (h i (R i).upper).1
  refine ⟨integrable_finsetSum _ (fun i _ ↦ hi i),?_⟩
  simp only [facePenalty]
  rw [integral_finsetSum univ (fun i _ ↦ hi i)]
  calc
    _ ≤ ∑ i, (C i*(4*r)+C i*(4*r)) := by
      apply sum_le_sum; intro i _
      rw [integral_add (h i _).1 (h i _).1]
      exact add_le_add (h i _).2 (h i _).2
    _ = _ := by simp only [← two_mul,← mul_sum,← sum_mul]; ring

theorem family_haar_penalty {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0<a i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H, 0<H →
      let P := fun ω ↦ tailPenalty (faceWidth H) (fun i ↦ W (a i) ω) (fun i ↦ fullValue (a i) H ω)
      Integrable P phaseLaw ∧ (∫ ω, P ω ∂phaseLaw) ≤ C*faceWidth H := by
  choose C hC hc using (fun i ↦ haar_prefix_tail (a i) (ha i))
  refine ⟨∑ i, C i,sum_nonneg (fun i _ ↦ hC i),?_⟩
  intro H hH
  let r := faceWidth H
  have rp : 0 < r := Real.rpow_pos_of_pos (by exact_mod_cast hH) _
  let f (i : Fin d) (ω : Phases) := (fullValue (a i) H ω-W (a i) ω)^2
  have hi (i : Fin d) : Integrable (f i) phaseLaw := by
    have x : MemLp (W (a i)) 2 phaseLaw := (memLp_const (mean (a i))).add (Lp.memLp (centered (a i)))
    have z : MemLp (fullValue (a i) H) 2 phaseLaw :=
      (fullValue_cont ..).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact (z.sub x).integrable_sq
  have hb (i : Fin d) : (∫ ω, f i ω/r^2 ∂phaseLaw) ≤ C i*r := by
    rw [integral_div]
    have eq (ω : Phases) : f i ω = (W (a i) ω-fullValue (a i) H ω)^2 := by dsimp [f]; ring
    simp_rw [eq]
    apply (div_le_div_of_nonneg_right (hc i H hH) (sq_nonneg r)).trans_eq
    calc
      _ = C i*((1/(H:ℝ)^(3/8:ℝ))/r^2) := by ring
      _ = _ := congrArg (C i*·) (faceWidth_tail hH)
  refine ⟨integrable_finsetSum _ (fun i _ ↦ (hi i).div_const _),?_⟩
  change (∫ ω, ∑ i, f i ω/r^2 ∂phaseLaw) ≤ _
  rw [integral_finsetSum _ (fun i _ ↦ (hi i).div_const _),sum_mul]
  exact sum_le_sum (fun i _ ↦ hb i)

theorem family_disk_penalty {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0<a i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, (dyadicPrimes3 Z).Nonempty →
      let H := lawNormCutoff d Z
      let F := fun p ↦ tailPenalty (faceWidth H) (fun i ↦ diskError (a i) p) (fun i ↦ diskPrefix (a i) H p)
      (∫ p, F p ∂(Measure.uniformOfFinset (dyadicPrimes3 Z))) ≤ C*faceWidth H := by
  choose C hC hc using (fun i ↦ dyadic_disk_prefix_tail (a i) (ha i))
  refine ⟨2*∑ i, C i,mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ hC i),?_⟩
  filter_upwards [Filter.eventually_all.mpr hc,lawCutoff_tail d] with Z h ht
  intro hP
  let H := lawNormCutoff d Z
  let r := faceWidth H
  let P := dyadicPrimes3 Z
  let f (i : Fin d) (p : ℕ) := (diskPrefix (a i) H p-diskError (a i) p)^2/r^2
  have hb (i : Fin d) : (∫ p, f i p ∂(Measure.uniformOfFinset P)) ≤ 2*C i*r := by
    rw [integral_finiteSample _ hP]
    have hh := h i H ht.1 ht.2.1
    have eq (p : ℕ) : f i p = (diskError (a i) p-diskPrefix (a i) H p)^2/r^2 := by dsimp [f]; ring
    simp_rw [eq]; rw [← sum_div,smul_eq_mul]
    change _ ≤ C i*(1/(H:ℝ)^(3/8:ℝ)+1/base Z) at hh
    calc
      _ = dyadicSquare Z (fun p ↦ diskError (a i) p-diskPrefix (a i) H p)/r^2 := by dsimp [dyadicSquare,P]; ring
      _ ≤ C i*(1/(H:ℝ)^(3/8:ℝ)+1/base Z)/r^2 := div_le_div_of_nonneg_right hh (sq_nonneg _)
      _ ≤ C i*(1/(H:ℝ)^(3/8:ℝ)+1/(H:ℝ)^(3/8:ℝ))/r^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_right ht.2.2 _) (hC i)) (sq_nonneg r)
      _ = _ := by
        have he := faceWidth_tail ht.1
        change (1/(H:ℝ)^(3/8:ℝ))/r^2 = r at he
        linear_combination 2*C i*he
  change (∫ p, ∑ i, f i p ∂(Measure.uniformOfFinset P)) ≤ _
  rw [integral_finsetSum _ (fun i _ ↦ finiteSample_integrable (f i) hP)]
  apply (sum_le_sum (fun i _ ↦ hb i)).trans_eq
  simp only [← sum_mul,← mul_sum]; rfl

end CommonPrime
