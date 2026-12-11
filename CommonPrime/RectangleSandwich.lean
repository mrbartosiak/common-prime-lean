module

public import CommonPrime.RectangleFaces
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Set Finset
open scoped Classical

def eventValue (p : Prop) : ℝ := if p then 1 else 0
theorem eventValue_bounds (p : Prop) : 0 ≤ eventValue p ∧ eventValue p ≤ 1 := by
  by_cases h : p <;> simp [eventValue,h]

def rectangleRamp {d : ℕ} (R : Fin d → AxisInterval) (k r : ℝ) (z : Fin d → ℝ) :=
  ∏ i, (R i).ramp k r (z i)

def tailPenalty {d : ℕ} (r : ℝ) (x z : Fin d → ℝ) := ∑ i, (z i-x i)^2/r^2

def facePenalty {d : ℕ} (R : Fin d → AxisInterval) (r : ℝ) (x : Fin d → ℝ) :=
  ∑ i, (eventValue (faceNear (R i).lower (4*r) (x i))+
    eventValue (faceNear (R i).upper (4*r) (x i)))

theorem rect_mem_iff {d : ℕ} {R : Fin d → AxisInterval} {x : Fin d → ℝ} :
    x ∈ rectangleSet R ↔ ∀ i, x i ∈ (R i).carrier := by simp [rectangleSet,Set.mem_pi]

theorem rectangleRamp_bounds {d : ℕ} (R : Fin d → AxisInterval) (k r : ℝ) (z : Fin d → ℝ) :
    0 ≤ rectangleRamp R k r z ∧ rectangleRamp R k r z ≤ 1 :=
  ⟨prod_nonneg (fun i _ ↦ ((R i).ramp_range k r _).1),
    prod_le_one₀ (fun i _ ↦ ((R i).ramp_range k r _).1) (fun i _ ↦ ((R i).ramp_range k r _).2)⟩

private theorem miss_penalty {d : ℕ} {x z : Fin d → ℝ} {r : ℝ} (hr : 0<r)
    (miss : ¬∀ i, |z i-x i| ≤ r) : 1 ≤ tailPenalty r x z := by
  push Not at miss
  obtain ⟨i,hi⟩ := miss
  apply le_trans _ (single_le_sum (f := fun j ↦ (z j-x j)^2/r^2)
    (fun j (_ : j ∈ (univ : Finset (Fin d))) ↦ by positivity) (mem_univ i))
  rw [le_div_iff₀ (by positivity),one_mul,← sq_abs (z i-x i)]
  exact pow_le_pow_left₀ hr.le hi.le 2

private theorem abs_neg_sub_neg (z x : ℝ) : |-z-(-x)| = |z-x| := by
  rw [show -z-(-x) = -(z-x) by ring,abs_neg]

theorem rectangle_ramp_sandwich {d : ℕ} (R : Fin d → AxisInterval) {r : ℝ} (hr : 0<r)
    (x z : Fin d → ℝ) :
    eventValue (x ∈ rectangleSet R) ≤ rectangleRamp R 2 r z + tailPenalty r x z ∧
    rectangleRamp R (-1) r z ≤ eventValue (x ∈ rectangleSet R) + tailPenalty r x z := by
  have P0 : 0 ≤ tailPenalty r x z := sum_nonneg fun _ _ ↦ by positivity
  have hmaj := rectangleRamp_bounds R 2 r z
  have hmin := rectangleRamp_bounds R (-1) r z
  have hf := eventValue_bounds (x ∈ rectangleSet R)
  by_cases near : ∀ i, |z i-x i| ≤ r
  · by_cases inside : x ∈ rectangleSet R
    · have h (i : Fin d) : (R i).ramp 2 r (z i) = 1 := by
        obtain ⟨lo,hi⟩ := rect_mem_iff.mp inside i
        rw [AxisInterval.ramp,faceRamp_major _ hr (by simpa only [abs_neg_sub_neg] using near i) lo,
          faceRamp_major _ hr (near i) hi,mul_one]
      simp only [eventValue,ite_eq_left inside]
      constructor
      · simp [rectangleRamp,h,P0]
      · linarith
    · have miss := mt rect_mem_iff.mpr inside
      push Not at miss
      obtain ⟨i,hi⟩ := miss
      have h : (R i).ramp (-1) r (z i) = 0 := by
        change ¬(_ ∧ _) at hi
        rcases not_and_or.mp hi with lo | up
        · rw [AxisInterval.ramp,faceRamp_minor _ hr (by simpa only [abs_neg_sub_neg] using near i) lo,zero_mul]
        · rw [AxisInterval.ramp,faceRamp_minor _ hr (near i) up,mul_zero]
      have hzero : rectangleRamp R (-1) r z = 0 := prod_eq_zero (mem_univ i) h
      simp only [eventValue,ite_eq_right inside,hzero,zero_add]
      exact ⟨add_nonneg hmaj.1 P0,P0⟩
  · have hh := miss_penalty hr near
    constructor <;> linarith

theorem rectangle_ramp_model {d : ℕ} (R : Fin d → AxisInterval) {r k : ℝ} (hr : 0<r)
    (hk : -1 ≤ k ∧ k ≤ 2) (x z : Fin d → ℝ) :
    |rectangleRamp R k r z-eventValue (x ∈ rectangleSet R)| ≤ tailPenalty r x z + facePenalty R r x := by
  let L (i : Fin d) := faceNear (R i).lower (4*r) (x i)
  let U (i : Fin d) := faceNear (R i).upper (4*r) (x i)
  have f0 (i : Fin d) : 0 ≤ eventValue (L i)+eventValue (U i) :=
    add_nonneg (eventValue_bounds _).1 (eventValue_bounds _).1
  have F0 : 0 ≤ facePenalty R r x := sum_nonneg fun i _ ↦ f0 i
  have P0 : 0 ≤ tailPenalty r x z := sum_nonneg fun _ _ ↦ by positivity
  have trivB : |rectangleRamp R k r z-eventValue (x ∈ rectangleSet R)| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := rectangleRamp_bounds R k r z
    obtain ⟨h₃,h₄⟩ := eventValue_bounds (x ∈ rectangleSet R)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  by_cases near : ∀ i, |z i-x i| ≤ r
  · by_cases far : ∀ i, ¬L i ∧ ¬U i
    · have h (i : Fin d) : (R i).ramp k r (z i) = eventValue (x i ∈ (R i).carrier) := by
        have refl : ¬faceNear (reflectFace (R i).lower) (4*r) (-x i) := by
          have hh := (far i).1
          rcases he : (R i).lower with _ | ⟨y,c⟩ <;> simpa only [L,he,reflectFace,Option.map,faceNear,abs_neg_sub_neg] using hh
        rw [AxisInterval.ramp,faceRamp_away _ hr (by simpa only [abs_neg_sub_neg] using near i) hk refl,
          faceRamp_away _ hr (near i) hk (far i).2]
        unfold AxisInterval.carrier eventValue
        simp only [Set.mem_ofPred_eq]; split_ifs <;> simp_all
      have eq : rectangleRamp R k r z = eventValue (x ∈ rectangleSet R) := by
        simp only [rectangleRamp,h,eventValue,rect_mem_iff]
        by_cases hit : ∀ i, x i ∈ (R i).carrier
        · simp [hit]
        · simp only [hit,ite_false]; push Not at hit; obtain ⟨i,hi⟩ := hit
          exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
      rw [eq,sub_self,abs_zero]; exact add_nonneg P0 F0
    · push Not at far
      obtain ⟨i,hi⟩ := far
      have hh : 1 ≤ eventValue (L i)+eventValue (U i) := by
        by_cases h : L i
        · simp [eventValue,h]; split_ifs <;> norm_num
        · have u : U i := by tauto
          simp [eventValue,h,u]
      have hsum : 1 ≤ facePenalty R r x := hh.trans (single_le_sum (fun j _ ↦ f0 j) (mem_univ i))
      linarith
  · have hh := miss_penalty hr near
    linarith

end CommonPrime
