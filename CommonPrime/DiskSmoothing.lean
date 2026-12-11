module

public import CommonPrime.DiskStability

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Set Finset Filter
open scoped Topology

theorem integrableOn_shiftedCount_mul (X : ℕ) {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun u ↦ (shiftedCount X u.1 u.2:ℝ)*f u) centerCell := by
  classical
  let D := planeDisk (Real.sqrt X)
  let s := diskCellIndices X
  have hd := (planeDisk_compact (Real.sqrt_nonneg (X:ℝ))).isClosed.measurableSet
  let S (z : ℤ × ℤ) := (fun u ↦ latticePoint z+u) ⁻¹' D
  have hm (z : ℤ × ℤ) : MeasurableSet (S z) := hd.preimage (measurable_const.add measurable_id)
  have he (u : ℝ × ℝ) (hu : u ∈ centerCell) : (∑ z ∈ s, (S z).indicator f u) = (shiftedCount X u.1 u.2:ℝ)*f u := by
    rw [shiftedCount_cell hu,sum_mul]
    apply sum_congr rfl; intro z _
    by_cases hz : latticePoint z+u ∈ D
    · have h' : u ∈ S z := hz
      simp [indicator_of_mem h',indicator_of_mem hz,D] at *
    · have h' : u ∉ S z := hz
      simp [indicator_of_notMem h',indicator_of_notMem hz,D] at *
  apply (integrable_finsetSum s (fun z _ ↦ (integrableOn_centerCell hf).indicator (hm z))).congr
  exact (ae_restrict_mem measurable_centerCell).mono he

theorem fejerPlane_moment {L : ℕ} (hL : 2≤L) :
    (∫ u in centerCell, (|u.1|+|u.2|)*fejerPlane L u) ≤ 4*(1+Real.log L)/L := by
  let S := Set.Ioc (-(1/2:ℝ)) (1/2)
  let k := fejerKernel L
  let h (x : ℝ) := |x| *k x
  have hi : (∫ x in S, k x)=1 := by
    have hh := fejer_mass (show 0<L by omega) (-(1/2:ℝ))
    rwa [show -(1/2:ℝ)+1=1/2 by norm_num,intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ)≤1/2)] at hh
  have he (u : ℝ × ℝ) : (|u.1|+|u.2|)*fejerPlane L u=h u.1*k u.2+k u.1*h u.2 := by dsimp [h,k,fejerPlane]; ring
  simp_rw [he]
  have hc : Continuous k := fejer_continuous L
  have hc' : Continuous h := continuous_abs.mul hc
  rw [integral_add (f := fun u : ℝ × ℝ ↦ h u.1*k u.2) (g := fun u : ℝ × ℝ ↦ k u.1*h u.2) (integrableOn_centerCell ((hc'.comp continuous_fst).mul (hc.comp continuous_snd)))
    (integrableOn_centerCell ((hc.comp continuous_fst).mul (hc'.comp continuous_snd)))]
  change (∫ u in S ×ˢ S, h u.1*k u.2 ∂(volume.prod volume))+(∫ u in S ×ˢ S, k u.1*h u.2 ∂(volume.prod volume)) ≤ _
  rw [setIntegral_prod_mul,setIntegral_prod_mul,hi,mul_one,one_mul,← two_mul]
  have hh := fejer_first_moment hL
  rw [intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ)≤1/2)] at hh
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

/-- Physical-space error of convolution with the two coordinate Fejér kernels.
The bound is uniform in the degree and includes the original closed boundary. -/
theorem smoothDisk_error {δ : ℝ} (hδ : 0<δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ L : ℕ, 2≤L →
    |smoothDiskCount X L-closedCount X| ≤ C*(X:ℝ)^δ*(1+Real.sqrt X*(4*(1+Real.log L)/L)) := by
  obtain ⟨C,hC,h⟩ := cell_shift_bound hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with X hX; intro L hL
  let K := fejerPlane L
  let d (u : ℝ × ℝ) := |u.1|+|u.2|
  let R := Real.sqrt X
  let A := C*(X:ℝ)^δ
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have ck : Continuous K := continuous_fejerPlane L
  have cd : Continuous d := continuous_fst.abs.add continuous_snd.abs
  have hn (u : ℝ × ℝ) : 0 ≤ K u := mul_nonneg (fejer_nonneg _ _) (fejer_nonneg _ _)
  have one : ∫ u in centerCell, K u=1 := fejerPlane_mass (by omega)
  have he : smoothDiskCount X L-closedCount X =
      ∫ u in centerCell, ((shiftedCount X u.1 u.2:ℝ)-closedCount X)*K u := by
    unfold smoothDiskCount
    simp_rw [sub_mul]
    rw [integral_sub (g := fun u : ℝ × ℝ ↦ (closedCount X:ℝ)*K u) (integrableOn_shiftedCount_mul X ck) (integrableOn_centerCell (continuous_const.mul ck)),
      integral_const_mul,one,mul_one]
  rw [he,← Real.norm_eq_abs]
  have hg : IntegrableOn (fun u ↦ A*(1+R*d u)*K u) centerCell :=
    integrableOn_centerCell ((continuous_const.mul (continuous_const.add (continuous_const.mul cd))).mul ck)
  apply (norm_integral_le_of_norm_le hg _).trans
  · have eq (u : ℝ × ℝ) : A*(1+R*d u)*K u=A*(K u+R*(d u*K u)) := by ring
    simp_rw [eq]
    rw [integral_const_mul,integral_add (g := fun u : ℝ × ℝ ↦ R*(d u*K u)) (integrableOn_centerCell ck)
      (integrableOn_centerCell (continuous_const.mul (cd.mul ck))),integral_const_mul,one]
    exact mul_le_mul_of_nonneg_left (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left (fejerPlane_moment hL) hr)) ha
  · filter_upwards [ae_restrict_mem measurable_centerCell] with u hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn u)]
    exact mul_le_mul_of_nonneg_right (hX u hu) (hn u)

end CommonPrime
