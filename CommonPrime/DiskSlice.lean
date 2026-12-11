module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import CommonPrime.Geometric

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Set

def planeDisk (R : ℝ) : Set (ℝ × ℝ) := {v | v.1^2+v.2^2 ≤ R^2}

theorem mem_planeDisk {R x y : ℝ} (hR : 0 ≤ R) :
    (x,y) ∈ planeDisk R ↔ x ∈ Icc (-R) R ∧
      y ∈ Icc (-Real.sqrt (R^2-x^2)) (Real.sqrt (R^2-x^2)) := by
  change x^2+y^2 ≤ R^2 ↔ _
  constructor
  · intro h
    have hx : x^2 ≤ R^2 := by linarith [sq_nonneg y]
    have hx' := (sq_le_sq.mp hx).trans_eq (abs_of_nonneg hR)
    have hy : y^2 ≤ (Real.sqrt (R^2-x^2))^2 := by rw [Real.sq_sqrt (by linarith)]; linarith
    exact ⟨abs_le.mp hx',abs_le.mp ((sq_le_sq.mp hy).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _)))⟩
  · rintro ⟨hx,hy⟩
    have hx' := sq_le_sq.mpr ((abs_le.mpr hx).trans_eq (abs_of_nonneg hR).symm)
    have hy' := sq_le_sq.mpr ((abs_le.mpr hy).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _)).symm)
    rw [Real.sq_sqrt (by linarith)] at hy'; linarith

theorem planeDisk_compact {R : ℝ} (hR : 0 ≤ R) : IsCompact (planeDisk R) := by
  have hc : IsClosed (planeDisk R) := isClosed_le (by fun_prop) continuous_const
  apply (isCompact_Icc (a := (-R,-R)) (b := (R,R))).of_isClosed_subset hc
  rintro ⟨x,y⟩ hx
  have hy : (y,x) ∈ planeDisk R := by change y^2+x^2≤R^2; simpa [planeDisk,add_comm] using hx
  obtain ⟨hx₁,hx₂⟩ := ((mem_planeDisk hR).mp hx).1
  obtain ⟨hy₁,hy₂⟩ := ((mem_planeDisk hR).mp hy).1
  exact ⟨⟨hx₁,hy₁⟩,⟨hx₂,hy₂⟩⟩

/-- Slicing the actual closed Euclidean disk in Cartesian coordinates.
The boundary is included at every section. -/
theorem planeDisk_slice {R : ℝ} (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ v in planeDisk R, f v.1) =
      ∫ x in Icc (-R) R, 2*Real.sqrt (R^2-x^2)*f x := by
  classical
  let D := planeDisk R
  have hs : MeasurableSet D := (planeDisk_compact hR).isClosed.measurableSet
  have hi : IntegrableOn (fun v : ℝ × ℝ ↦ f v.1) D :=
    (hf.comp continuous_fst).continuousOn.integrableOn_compact (planeDisk_compact hR)
  rw [← integral_indicator hs]
  change ∫ v : ℝ × ℝ, D.indicator (fun v ↦ f v.1) v ∂(volume.prod volume) = _
  rw [integral_prod _ (hi.integrable_indicator hs),← integral_indicator measurableSet_Icc]
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro x
  by_cases hx : x ∈ Icc (-R) R
  · rw [indicator_of_mem hx]
    let B := Real.sqrt (R^2-x^2)
    have eq (y : ℝ) : D.indicator (fun v ↦ f v.1) (x,y) = (Icc (-B) B).indicator (fun _ ↦ f x) y := by
      by_cases hy : y ∈ Icc (-B) B
      · simp [(mem_planeDisk hR).mpr ⟨hx,hy⟩,hy,D]
      · have hn : (x,y) ∉ planeDisk R := fun h ↦ hy ((mem_planeDisk hR).mp h).2
        simp [D,hy,hn]
    simp_rw [eq]
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Real.volume_real_Icc_of_le (by dsimp [B]; linarith [Real.sqrt_nonneg (R^2-x^2)])]
    dsimp [B]; ring
  · rw [indicator_of_notMem hx]
    have hz (y : ℝ) : D.indicator (fun v ↦ f v.1) (x,y)=0 :=
      indicator_of_notMem (fun h ↦ hx ((mem_planeDisk hR).mp h).1) _
    simp [hz]

end CommonPrime
