module

public import CommonPrime.DiskSlice

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Complex MeasureTheory Set

def diskCosCoeff (R k l : ℝ) :=
  ∫ v in planeDisk R, Real.cos (2*Real.pi*(k*v.1+l*v.2))

private theorem complex_disk_preimage {R : ℝ} (hR : 0 ≤ R) :
    Complex.measurableEquivRealProd ⁻¹' planeDisk R = Metric.closedBall (0:ℂ) R := by
  ext z
  change z.re^2+z.im^2 ≤ R^2 ↔ _
  rw [Metric.mem_closedBall,dist_zero_right,← sq_le_sq₀ (norm_nonneg z) hR,← Complex.normSq_eq_norm_sq]
  simp [Complex.normSq_apply,sq]

/-- Rotation sends the frequency vector to the horizontal axis while preserving
both plane area and the entire closed disk. -/
theorem diskCosCoeff_rotate {R : ℝ} (hR : 0 ≤ R) (k l : ℝ) :
    diskCosCoeff R k l = diskCosCoeff R (Real.sqrt (k^2+l^2)) 0 := by
  let ξ := Complex.mk k l
  let q := ‖ξ‖
  have qeq : Real.sqrt (k^2+l^2)=q := by
    change Real.sqrt _=‖ξ‖
    rw [← Real.sqrt_sq (norm_nonneg ξ),← Complex.normSq_eq_norm_sq]
    simp [ξ,Complex.normSq_apply,sq]
  by_cases h : q=0
  · have hz := norm_eq_zero.mp (show ‖ξ‖=0 from h)
    have hk : k=0 := congrArg Complex.re hz
    have hl : l=0 := congrArg Complex.im hz
    rw [qeq,h,hk,hl]
  let w : Circle := ⟨ξ/(q:ℂ),mem_sphere_zero_iff_norm.mpr (by simp [q,h])⟩
  let E := rotation w
  have pre : E ⁻¹' Metric.closedBall (0:ℂ) R = Metric.closedBall 0 R := by
    ext z; simp
  let f (z : ℂ) := Real.cos (2*Real.pi*(k*z.re+l*z.im))
  have hi := E.measurePreserving.setIntegral_preimage_emb E.toHomeomorph.measurableEmbedding f (Metric.closedBall 0 R)
  rw [pre] at hi
  have hh (z : ℂ) : f (E z) = Real.cos (2*Real.pi*(q*z.re)) := by
    have qsq : q^2=k^2+l^2 := by rw [← qeq,Real.sq_sqrt (by positivity)]
    change Real.cos (2*Real.pi*(k*(ξ/(q:ℂ)*z).re+l*(ξ/(q:ℂ)*z).im))=_
    congr 2
    simp [ξ,Complex.mul_re,Complex.mul_im,div_eq_mul_inv]
    field_simp
    linear_combination z.re * qsq.symm
  have eq (k l : ℝ) : diskCosCoeff R k l = ∫ z in Metric.closedBall (0:ℂ) R, Real.cos (2*Real.pi*(k*z.re+l*z.im)) := by
    unfold diskCosCoeff
    rw [← Complex.volume_preserving_equiv_real_prod.setIntegral_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding _ _,complex_disk_preimage hR]
    rfl
  rw [eq,eq,qeq]
  simp only [zero_mul,add_zero]
  change (∫ z in Metric.closedBall (0:ℂ) R, f z) = _
  rw [← hi]; simp_rw [hh]

theorem diskCosCoeff_slice {R : ℝ} (hR : 0 ≤ R) (k l : ℝ) :
    diskCosCoeff R k l = ∫ x in Icc (-R) R, 2*Real.sqrt (R^2-x^2)*
      Real.cos (2*Real.pi*(Real.sqrt (k^2+l^2)*x)) := by
  rw [diskCosCoeff_rotate hR,diskCosCoeff]
  simp only [zero_mul,add_zero]
  exact planeDisk_slice hR (fun x ↦ Real.cos (2*Real.pi*(Real.sqrt (k^2+l^2)*x))) (by fun_prop)

end CommonPrime
