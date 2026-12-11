module

public import CommonPrime.DiskCells
public import CommonPrime.FejerMoment

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Set Finset Filter
open scoped Topology

theorem cell_shift_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ u ∈ centerCell,
      |(shiftedCount X u.1 u.2:ℝ)-closedCount X| ≤
        C*(X:ℝ)^δ*(1+Real.sqrt X*(|u.1|+|u.2|)) := by
  obtain ⟨C,hC,hc⟩ := annulus_shell_bound hδ
  refine ⟨5*C*(2:ℝ)^δ,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 16] with X hX
  intro u hu
  let R := Real.sqrt X
  let ρ := |u.1|+|u.2|
  let w := ⌈2*R*ρ+ρ^2⌉₊
  have tr : 0 ≤ R := Real.sqrt_nonneg _
  have hx : (16:ℝ) ≤ X := by exact_mod_cast hX
  have hr : R^2=X := Real.sq_sqrt (Nat.cast_nonneg _)
  have he : 4 ≤ R := (sq_le_sq₀ (by norm_num) tr).mp (by linarith only [hr,hx])
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ' : ρ ≤ 1 := by
    obtain ⟨hu₁,hu₂⟩ := hu
    have h₁ := abs_le.mpr ⟨hu₁.1.le,hu₁.2⟩
    have h₂ := abs_le.mpr ⟨hu₂.1.le,hu₂.2⟩
    dsimp [ρ]; linarith
  have hs : u.1^2+u.2^2 ≤ ρ^2 := by dsimp [ρ]; nlinarith only [sq_abs u.1,sq_abs u.2,mul_nonneg (abs_nonneg u.1) (abs_nonneg u.2)]
  have hw : (w:ℝ) ≤ 2*R*ρ+2 := by
    have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2*R*ρ+ρ^2)
    change (w:ℝ)<_ at hh
    nlinarith only [hh,pow_le_pow_left₀ hρ hρ' 2]
  have hwX : w<X := by
    apply (Nat.cast_lt (α := ℝ)).mp; rw [← hr]
    nlinarith only [hw,mul_le_mul_of_nonneg_left hρ' (by positivity : 0≤2*R),mul_nonneg (sub_nonneg.mpr he) tr,he]
  have hb := (shiftedCount_error hρ hs hwX).trans (hc X w hwX)
  have hsum : ((X+w:ℕ):ℝ)^δ ≤ (2:ℝ)^δ*(X:ℝ)^δ := by
    rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    apply Real.rpow_le_rpow (by positivity) _ hδ.le
    push_cast; linarith only [(by exact_mod_cast hwX : (w:ℝ)<X)]
  apply hb.trans
  calc
    _ ≤ C*(5+4*R*ρ)*((2:ℝ)^δ*(X:ℝ)^δ) := by
      apply mul_le_mul
      · apply mul_le_mul_of_nonneg_left _ hC; linarith
      · exact hsum
      · positivity
      · positivity
    _ ≤ _ := by
      change _ ≤ 5*C*2^δ*X^δ*(1+R*ρ)
      nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) δ)) (Real.rpow_nonneg (Nat.cast_nonneg X) δ)) tr) hρ]

def fejerPlane (L : ℕ) (u : ℝ × ℝ) := fejerKernel L u.1*fejerKernel L u.2
def smoothDiskCount (X L : ℕ) := ∫ u in centerCell, (shiftedCount X u.1 u.2:ℝ)*fejerPlane L u

theorem continuous_fejerPlane (L : ℕ) : Continuous (fejerPlane L) :=
  ((fejer_continuous L).comp continuous_fst).mul ((fejer_continuous L).comp continuous_snd)

theorem integrableOn_centerCell {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IntegrableOn f centerCell := by
  apply (hf.continuousOn.integrableOn_compact (isCompact_Icc (a := (-(1:ℝ),-(1:ℝ))) (b := (1,1)))).mono_set
  intro x hx; obtain ⟨hx₁,hx₂⟩ := hx
  exact ⟨⟨by linarith [hx₁.1],by linarith [hx₂.1]⟩,⟨by linarith [hx₁.2],by linarith [hx₂.2]⟩⟩

theorem fejerPlane_mass {L : ℕ} (hL : 0<L) : ∫ u in centerCell, fejerPlane L u = 1 := by
  have hh := fejer_mass hL (-(1/2:ℝ))
  rw [show -(1/2:ℝ)+1=1/2 by norm_num,intervalIntegral.integral_of_le (by norm_num : -(1/2:ℝ)≤1/2)] at hh
  unfold fejerPlane centerCell
  rw [show (volume : Measure (ℝ × ℝ))=volume.prod volume from rfl,setIntegral_prod_mul,hh,one_mul]

end CommonPrime
