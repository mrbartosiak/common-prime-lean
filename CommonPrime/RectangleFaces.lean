module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.MetricSpace.Lipschitz

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Set Finset
open scoped Classical

/-- A missing bound is infinite. At a finite endpoint the Boolean is true
for a closed face and false for an open face. -/
abbrev FaceEndpoint := Option (ℝ × Bool)

structure AxisInterval where
  lower : FaceEndpoint
  upper : FaceEndpoint

def upperFace (b : FaceEndpoint) (x : ℝ) : Prop :=
  match b with
  | none => True
  | some (t,closed) => if closed then x ≤ t else x < t

def reflectFace (b : FaceEndpoint) : FaceEndpoint := b.map fun z ↦ (-z.1,z.2)

def AxisInterval.carrier (I : AxisInterval) : Set ℝ :=
  {x | upperFace (reflectFace I.lower) (-x) ∧ upperFace I.upper x}

def rectangleSet {d : ℕ} (R : Fin d → AxisInterval) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun i ↦ (R i).carrier)

theorem upperFace_measurable (b : FaceEndpoint) : MeasurableSet {x : ℝ | upperFace b x} := by
  rcases b with _ | ⟨t,c⟩
  · exact MeasurableSet.univ
  · cases c
    · exact measurableSet_Iio
    · exact measurableSet_Iic

theorem AxisInterval.measurable_carrier (I : AxisInterval) : MeasurableSet I.carrier :=
  ((upperFace_measurable (reflectFace I.lower)).preimage measurable_neg).inter
    (upperFace_measurable I.upper)

theorem measurable_rectangleSet {d : ℕ} (R : Fin d → AxisInterval) :
    MeasurableSet (rectangleSet R) := MeasurableSet.pi Set.countable_univ (fun i _ ↦ (R i).measurable_carrier)

def clampUnit (x : ℝ) := max (min x 1) 0

theorem clampUnit_range (x : ℝ) : 0 ≤ clampUnit x ∧ clampUnit x ≤ 1 :=
  ⟨le_max_right ..,max_le (min_le_right ..) zero_le_one⟩

theorem clampUnit_lip (x y : ℝ) : |clampUnit x-clampUnit y| ≤ |x-y| := by
  apply (abs_max_sub_max_le_abs ..).trans
  simpa only [sub_self,abs_zero,max_eq_left (abs_nonneg (x-y))] using abs_min_sub_min_le_max x 1 y 1

/-- With multiplier 2 this majorizes an upper face after perturbing by r.
With multiplier −1 it minorizes the face after the same perturbation. -/
def faceRamp (b : FaceEndpoint) (k r x : ℝ) :=
  match b with
  | none => 1
  | some (t,_) => clampUnit (k+(t-x)/r)

theorem faceRamp_range (b : FaceEndpoint) (k r x : ℝ) :
    0 ≤ faceRamp b k r x ∧ faceRamp b k r x ≤ 1 := by
  rcases b with _ | ⟨t,c⟩
  · exact ⟨zero_le_one,le_rfl⟩
  · exact clampUnit_range _

theorem faceRamp_lip (b : FaceEndpoint) (k : ℝ) {r : ℝ} (hr : 0<r) (x y : ℝ) :
    |faceRamp b k r x-faceRamp b k r y| ≤ |x-y|/r := by
  rcases b with _ | ⟨t,c⟩
  · simp [faceRamp]; positivity
  · apply (clampUnit_lip ..).trans_eq
    rw [show (k+(t-x)/r)-(k+(t-y)/r) = -(x-y)/r by ring,abs_div,abs_neg,abs_of_pos hr]

theorem faceRamp_major (b : FaceEndpoint) {r x z : ℝ} (hr : 0<r) (hnear : |z-x| ≤ r)
    (hx : upperFace b x) : faceRamp b 2 r z = 1 := by
  rcases b with _ | ⟨t,c⟩
  · rfl
  · have hxt : x ≤ t := by cases c <;> simp [upperFace] at hx <;> grind
    have h : -(1:ℝ) ≤ (t-z)/r := (le_div_iff₀ hr).mpr (by linarith [(abs_le.mp hnear).2])
    simp [faceRamp,clampUnit,min_eq_right (by linarith : 1 ≤ 2+(t-z)/r)]

theorem faceRamp_minor (b : FaceEndpoint) {r x z : ℝ} (hr : 0<r) (hnear : |z-x| ≤ r)
    (hx : ¬upperFace b x) : faceRamp b (-1) r z = 0 := by
  rcases b with _ | ⟨t,c⟩
  · exact False.elim (hx trivial)
  · have htx : t ≤ x := by cases c <;> simp [upperFace] at hx <;> grind
    have h : (t-z)/r ≤ 1 := (div_le_one hr).mpr (by linarith [(abs_le.mp hnear).1])
    have hn : min (-1+(t-z)/r) 1 ≤ 0 := (min_le_left ..).trans (by linarith)
    exact max_eq_right hn

def faceNear (b : FaceEndpoint) (r x : ℝ) : Prop :=
  match b with
  | none => False
  | some (t,_) => |x-t| ≤ r

theorem faceRamp_away (b : FaceEndpoint) {r x z k : ℝ} (hr : 0<r) (hnear : |z-x| ≤ r)
    (hk : -1 ≤ k ∧ k ≤ 2) (hfar : ¬faceNear b (4*r) x) :
    faceRamp b k r z = if upperFace b x then 1 else 0 := by
  classical
  rcases b with _ | ⟨t,c⟩
  · simp [faceRamp,upperFace]
  · change ¬ |x-t| ≤ 4*r at hfar
    obtain hh | hh := lt_or_ge x t
    · rw [abs_of_neg (sub_neg.mpr hh)] at hfar
      have h : 1 ≤ k+(t-z)/r := by
        have : 2 ≤ (t-z)/r := (le_div_iff₀ hr).mpr (by linarith [(abs_le.mp hnear).2])
        linarith [hk.1]
      have hx : upperFace (some (t,c)) x := by cases c <;> simp [upperFace,hh,hh.le]
      simp [faceRamp,clampUnit,min_eq_right h,hx]
    · rw [abs_of_nonneg (sub_nonneg.mpr hh)] at hfar
      have h : k+(t-z)/r ≤ 0 := by
        have : (t-z)/r ≤ -2 := (div_le_iff₀ hr).mpr (by linarith [(abs_le.mp hnear).1])
        linarith [hk.2]
      have hx : ¬upperFace (some (t,c)) x := by cases c <;> simp [upperFace] <;> linarith
      simp only [hx,ite_false,faceRamp,clampUnit]
      exact max_eq_right ((min_le_left ..).trans h)

def AxisInterval.ramp (I : AxisInterval) (k r x : ℝ) :=
  faceRamp (reflectFace I.lower) k r (-x)*faceRamp I.upper k r x

theorem AxisInterval.ramp_range (I : AxisInterval) (k r x : ℝ) :
    0 ≤ I.ramp k r x ∧ I.ramp k r x ≤ 1 := by
  obtain ⟨ha,hb⟩ := faceRamp_range (reflectFace I.lower) k r (-x)
  obtain ⟨hc,hd⟩ := faceRamp_range I.upper k r x
  exact ⟨mul_nonneg ha hc,(mul_le_of_le_one_left hc hb).trans hd⟩

theorem AxisInterval.ramp_lip (I : AxisInterval) (k : ℝ) {r : ℝ} (hr : 0<r) (x y : ℝ) :
    |I.ramp k r x-I.ramp k r y| ≤ 2*|x-y|/r := by
  let f (z : ℝ) := faceRamp (reflectFace I.lower) k r (-z)
  let g (z : ℝ) := faceRamp I.upper k r z
  have hf : |f x-f y| ≤ |x-y|/r := by
    simpa only [f,show -x-(-y) = -(x-y) by ring,abs_neg] using faceRamp_lip (reflectFace I.lower) k hr (-x) (-y)
  have hg := faceRamp_lip I.upper k hr x y
  have e : I.ramp k r x-I.ramp k r y = (f x-f y)*g x+f y*(g x-g y) := by
    dsimp [AxisInterval.ramp,f,g]; ring
  rw [e]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (faceRamp_range I.upper k r x).1,
    abs_of_nonneg (faceRamp_range (reflectFace I.lower) k r (-y)).1]
  have h₁ := (mul_le_of_le_one_right (abs_nonneg (f x-f y)) (faceRamp_range I.upper k r x).2).trans hf
  have h₂ := (mul_le_of_le_one_left (abs_nonneg (g x-g y)) (faceRamp_range (reflectFace I.lower) k r (-y)).2).trans hg
  exact (add_le_add h₁ h₂).trans_eq (by ring)

end CommonPrime
