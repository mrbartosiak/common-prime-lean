module

public import CommonPrime.InertSignature
public import CommonPrime.Prediction
public import Mathlib.Probability.Moments.Covariance

@[expose] public section
noncomputable section
namespace CommonPrime
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Real Topology

private theorem harmonic_pos_of_pos {k : ℕ} (hk : 0 < k) : 0 < harmonic k := by
  have h := (parts_spec k).1
  by_contra! hz
  simp [Nat.eq_zero_of_le_zero hz] at h
  omega

/-- Cross-scale inner products retain the two original shell weights. -/
theorem inner_mode_cross {a b m n : ℕ} (ham : 0 < a*m) (hbn : 0 < b*n) :
    inner ℝ (mode a m) (mode b n) =
      if a*m = b*n ∧ 1 < radical (a*m) then weight m * weight n / 2 else 0 := by
  rw [mode, mode, ContinuousMap.inner_toLp]
  change (∫ u, term b n u * (starRingEnd ℝ) (term a m u) ∂phaseLaw) = _
  simp only [starRingEnd_apply, star_trivial, term, centeredWave]
  by_cases hm : 1 < radical (a*m)
  · by_cases hn : 1 < radical (b*n)
    · simp only [hm,hn,↓reduceDIte,and_true]
      simp_rw [show ∀ x y : ℝ, weight n * x * (weight m * y) =
        (weight n * weight m) * (x*y) by intros; ring]
      rw [integral_const_mul,shared_wave_pair _ _ (harmonic_pos_of_pos hbn)
        (harmonic_pos_of_pos ham)]
      have eq : (label (b*n) hn = label (a*m) hm ∧ harmonic (b*n) = harmonic (a*m)) ↔ a*m = b*n := by
        constructor
        · rintro ⟨hl,hk⟩
          have hr : radical (b*n) = radical (a*m) := congrArg Subtype.val hl
          calc
            a*m = harmonic (a*m)^2 * radical (a*m) := (parts_spec _).1.symm
            _ = harmonic (b*n)^2 * radical (b*n) := by rw [hk,hr]
            _ = b*n := (parts_spec _).1
        · intro h
          exact ⟨Subtype.ext (congrArg radical h.symm),congrArg harmonic h.symm⟩
      rw [if_congr eq rfl rfl]
      split_ifs <;> ring
    · have hne : a*m ≠ b*n := fun h ↦ hn (h ▸ hm)
      simp [hn,hne]
  · simp [hm]

private theorem inner_mode_cross_nonneg {a b m n : ℕ} (ham : 0 < a*m) (hbn : 0 < b*n) :
    0 ≤ inner ℝ (mode a m) (mode b n) := by
  rw [inner_mode_cross ham hbn]
  split_ifs
  · exact div_nonneg (mul_nonneg (weight_nonneg _) (weight_nonneg _)) (by norm_num)
  · exact le_rfl

/-- The covariance of the full Haar readings is the centered Hilbert inner product. -/
theorem covariance_W {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    covariance (W a) (W b) phaseLaw = inner ℝ (centered a) (centered b) := by
  rw [covariance,W_mean ha,W_mean hb,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with u
  simp [W,mul_comm]

/-- Theorem 3, strict positivity for equal signatures. This includes the diagonal. -/
theorem positive_covariance_of_signature {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : inertSignature a = inertSignature b) : 0 < covariance (W a) (W b) phaseLaw := by
  obtain ⟨m,n,hm,hn,hrm,hrn,he,hns⟩ := equal_signature_witness ha hb hs
  have posWeight {j : ℕ} (hj : 0 < j) (hr : r₂ j ≠ 0) : 0 < weight j := by
    have := Nat.pos_of_ne_zero hr
    unfold weight
    positivity
  have hrad : 1 < radical (a*m) := by
    have h := (parts_spec (a*m)).2
    have hne := mt h.2.mp hns
    have hpos := Nat.pos_of_ne_zero h.1.ne_zero
    omega
  have witness : 0 < inner ℝ (mode a m) (mode b n) := by
    rw [inner_mode_cross (Nat.mul_pos ha hm) (Nat.mul_pos hb hn),ite_eq_left ⟨he,hrad⟩]
    exact div_pos (mul_pos (posWeight hm hrm) (posWeight hn hrn)) (by norm_num)
  rw [covariance_W ha hb]
  apply lt_of_lt_of_le witness
  apply ge_of_tendsto ((centered_tendsto ha).inner (centered_tendsto hb))
  filter_upwards [eventually_ge_atTop (max m n)] with H hH
  have hmH : m-1 ∈ range H := mem_range.mpr (by omega)
  have hnH : n-1 ∈ range H := mem_range.mpr (by omega)
  have hnon (i j : ℕ) := inner_mode_cross_nonneg (Nat.mul_pos ha (Nat.succ_pos i))
    (Nat.mul_pos hb (Nat.succ_pos j))
  simp only [prefixL,inner_sum,sum_inner]
  calc
    _ = inner ℝ (mode a ((m-1)+1)) (mode b ((n-1)+1)) := by
      rw [Nat.sub_add_cancel hm,Nat.sub_add_cancel hn]
    _ ≤ ∑ i ∈ range H, inner ℝ (mode a (i+1)) (mode b ((n-1)+1)) :=
      single_le_sum (fun i _ ↦ hnon i (n-1)) hmH
    _ ≤ _ := single_le_sum (fun j _ ↦ sum_nonneg fun i _ ↦ hnon i j) hnH

end CommonPrime
