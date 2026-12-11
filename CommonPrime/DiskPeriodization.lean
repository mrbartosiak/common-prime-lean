module

public import CommonPrime.DiskCells

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Set Finset

/-- Exact unfolding of a periodic test against the translated closed lattice
count. Every lattice point on a circle boundary is retained. -/
theorem shiftedCount_periodization (X : ℕ) (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (period : ∀ (z : ℤ × ℤ) (x : ℝ × ℝ), f (latticePoint z+x)=f x) :
    (∫ x in centerCell, (shiftedCount X x.1 x.2:ℝ)*f x) = ∫ y in planeDisk (Real.sqrt X), f y := by
  classical
  let D := planeDisk (Real.sqrt X)
  let F := D.indicator f
  let s := diskCellIndices X
  let U := ⋃ z ∈ s, diskCell z
  have hD := (planeDisk_compact (Real.sqrt_nonneg (X:ℝ))).isClosed.measurableSet
  have hF : Integrable F := (hf.continuousOn.integrableOn_compact (planeDisk_compact (Real.sqrt_nonneg _))).integrable_indicator hD
  have emb (z : ℤ × ℤ) : MeasurableEmbedding (fun x ↦ latticePoint z+x) :=
    (Homeomorph.addLeft (latticePoint z)).measurableEmbedding
  have pres (z : ℤ × ℤ) : MeasurePreserving (fun x ↦ latticePoint z+x) := (measurePreserving_add_left (volume : Measure ℝ) (z.1:ℝ)).prod (measurePreserving_add_left (volume : Measure ℝ) (z.2:ℝ))
  have cell_meas (z : ℤ × ℤ) : MeasurableSet (diskCell z) :=
    (emb z).measurableSet_image.mpr measurable_centerCell
  have fi (z : ℤ × ℤ) : Integrable (fun x ↦ F (latticePoint z+x)) :=
    (pres z).integrable_comp_of_integrable hF
  have hU : MeasurableSet U := MeasurableSet.biUnion s.countable_toSet (fun z _ ↦ cell_meas z)
  have he (x : ℝ × ℝ) (hx : x ∈ centerCell) :
      (shiftedCount X x.1 x.2:ℝ)*f x=∑ z ∈ s, F (latticePoint z+x) := by
    rw [shiftedCount_cell hx,sum_mul]; apply sum_congr rfl; intro z _
    unfold F
    by_cases h : latticePoint z+x ∈ D
    · simp [D] at h; simp [h,D,period]
    · simp [D] at h; simp [h,D]
  change _ = ∫ y in D, f y
  calc
    _ = ∫ x in centerCell, ∑ z ∈ s, F (latticePoint z+x) := setIntegral_congr_fun measurable_centerCell he
    _ = ∑ z ∈ s, ∫ x in centerCell, F (latticePoint z+x) := integral_finsetSum _ (fun z _ ↦ (fi z).integrableOn)
    _ = ∑ z ∈ s, ∫ y in diskCell z, F y := by
      apply sum_congr rfl; intro z _; exact ((pres z).setIntegral_image_emb (emb z) F centerCell).symm
    _ = ∫ y in U, F y := (integral_biUnion_finset s (fun z _ ↦ cell_meas z)
      (fun z _ w _ h ↦ diskCell_disjoint h) (fun _ _ ↦ hF.integrableOn)).symm
    _ = ∫ y, F y := by
      rw [← integral_indicator hU]; apply integral_congr_ae; apply Filter.Eventually.of_forall; intro y
      by_cases hy : y ∈ U
      · simp [hy]
      · have hd : y ∉ D := fun h ↦ hy (diskCells_cover X h)
        simp [hy,F,hd]
    _ = _ := integral_indicator hD

end CommonPrime
