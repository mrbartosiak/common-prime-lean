module

public import CommonPrime.DyadicTests

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset Filter
open scoped Classical Topology

def diskVector {d : ℕ} (a : Fin d → ℕ) (p : ℕ) := fun i ↦ diskError (a i) p
def haarVector {d : ℕ} (a : Fin d → ℕ) (ω : Phases) := fun i ↦ W (a i) ω

def empiricalRect {d : ℕ} (a : Fin d → ℕ) (P : Finset ℕ) (R : Fin d → AxisInterval) : ℝ :=
  ((P.filter (fun p ↦ diskVector a p ∈ rectangleSet R)).card:ℝ)/P.card
def haarRect {d : ℕ} (a : Fin d → ℕ) (R : Fin d → AxisInterval) : ℝ :=
  phaseLaw.real ((haarVector a) ⁻¹' rectangleSet R)

theorem dyadic_rectangle_rate {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0<a i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ R : Fin d → AxisInterval,
      |empiricalRect a (dyadicPrimes3 Z) R-haarRect a R| ≤ C*lawRate Z := by
  obtain ⟨A,hA,hface⟩ := family_face_penalty a ha
  obtain ⟨B,hB,hhaar⟩ := family_haar_penalty a ha
  obtain ⟨C,hC,hdisk⟩ := family_disk_penalty a ha
  obtain ⟨D,hD,htest⟩ := dyadic_rectangle_tests a
  obtain ⟨K,hK,hs⟩ := lawCutoff_rate d
  refine ⟨(D+C+B+A)*K,by positivity,?_⟩
  filter_upwards [hdisk,htest,hs,lawCutoff_tail d,dyadic_nonempty_large] with Z hp ht hscale hH hP
  intro R
  let H := lawNormCutoff d Z
  let r := faceWidth H
  let P := dyadicPrimes3 Z
  let μ := Measure.uniformOfFinset P
  have : IsProbabilityMeasure μ := finiteSample_prob hP
  let Zp p := fun i ↦ diskPrefix (a i) H p
  let Up ω := fun i ↦ fullValue (a i) H ω
  have hr : 0<r := Real.rpow_pos_of_pos (by exact_mod_cast hH.1) _
  obtain ⟨hiY,hy⟩ := hhaar H hH.1
  obtain ⟨hiF,hf⟩ := hface R r hr
  have cmp := rectangle_comparison (μ := μ) (ν := phaseLaw) R hr (diskVector a) Zp
    (haarVector a) Up (measurable_of_countable _) (measurable_of_countable _)
    (Measurable.of_eval (fun i ↦ reading_measurable (a i))) (Measurable.of_eval (fun i ↦ (fullValue_cont (a i) H).measurable))
    (finiteSample_integrable _ hP) hiY hiF (fun k _ ↦ ht R k)
  change |(Measure.uniformOfFinset P).real _-haarRect a R| ≤ _ at cmp
  rw [finiteSample_real] at cmp
  apply cmp.trans
  calc
    _ ≤ D*r+C*r+B*r+A*r := add_le_add (add_le_add (add_le_add le_rfl (hp hP)) hy) hf
    _ = (D+C+B+A)*r := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hscale (by positivity)

private def centeredRect {d : ℕ} (a : Fin d → ℕ) (R : Fin d → AxisInterval) (p : ℕ) :=
  eventValue (diskVector a p ∈ rectangleSet R)-haarRect a R

private theorem centeredRect_bound {d : ℕ} (a : Fin d → ℕ) (R : Fin d → AxisInterval) (p : ℕ) :
    |centeredRect a R p| ≤ 1 := by
  obtain ⟨hl,hu⟩ := eventValue_bounds (diskVector a p ∈ rectangleSet R)
  have hlo : 0 ≤ haarRect a R := measureReal_nonneg
  have hhi : haarRect a R ≤ 1 := measureReal_le_one
  unfold centeredRect; exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem centeredRect_sum {d : ℕ} (a : Fin d → ℕ) (R : Fin d → AxisInterval)
    {P : Finset ℕ} (hP : P.Nonempty) :
    (∑ p ∈ P, centeredRect a R p) = (empiricalRect a P R-haarRect a R)*P.card := by
  have q : (∑ p ∈ P, eventValue (diskVector a p ∈ rectangleSet R)) =
      ((P.filter (fun p ↦ diskVector a p ∈ rectangleSet R)).card:ℝ) := by
    simp [eventValue]
  have pc : (P.card:ℝ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
  simp only [centeredRect,sum_sub_distrib,q,sum_const,nsmul_eq_mul,empiricalRect]
  field_simp

theorem cumulative_rectangle_rate {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0<a i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℕ in atTop, ∀ R : Fin d → AxisInterval,
      |empiricalRect a (primes3 T) R-haarRect a R| ≤ C*lawRate T := by
  obtain ⟨C,hC,h⟩ := dyadic_rectangle_rate a ha
  have hd : ∀ᶠ Z : ℕ in atTop, ∀ R : Fin d → AxisInterval, |∑ p ∈ dyadicPrimes3 Z, centeredRect a R p| ≤
      C*lawRate Z*(dyadicPrimes3 Z).card := by
    filter_upwards [h,dyadic_nonempty_large] with Z hz hP
    intro R; rw [centeredRect_sum a R hP,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (dyadicPrimes3 Z).card)]
    exact mul_le_mul_of_nonneg_right (hz R) (Nat.cast_nonneg _)
  have hc := cumulative_signed_rate (centeredRect a) (centeredRect_bound a) hC hd
  refine ⟨16+2*(C+1),by positivity,?_⟩
  filter_upwards [hc,primes3_card_atTop.eventually_ge_atTop 1] with T ht hcard
  intro R
  have hp := Finset.card_pos.mp hcard
  have hb := ht R
  rw [centeredRect_sum a R hp,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (primes3 T).card)] at hb
  exact le_of_mul_le_mul_right hb (by exact_mod_cast hcard : (0:ℝ)<(primes3 T).card)

/-- The empirical joint law in Theorem 3, at a real endpoint T and with one
common prime for every coordinate. Only the finite positive family affects
the constant and the eventual threshold. -/
theorem joint_rectangle_rate {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0<a i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in atTop, ∀ R : Fin d → AxisInterval,
      |empiricalRect a (primes3 ⌊T⌋₊) R-haarRect a R| ≤ C*lawRate T := by
  obtain ⟨C,hC,h⟩ := cumulative_rectangle_rate a ha
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [tendsto_nat_floor_atTop.eventually h,(loglogSize_atTop.comp
    (tendsto_nat_floor_atTop (α := ℝ))).eventually_ge_atTop (Real.log 4),eventually_ge_atTop (3:ℝ)] with T ht hl hT
  intro R
  let N := ⌊T⌋₊
  have N2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith)
  have n2 : (2:ℝ) ≤ N := by exact_mod_cast N2
  have nt : (N:ℝ) ≤ T := Nat.floor_le (by linarith)
  have upper := Nat.lt_floor_add_one T
  have n4 : T ≤ (N:ℝ)^4 := by
    change T < (N:ℝ)+1 at upper
    have := pow_le_pow_right₀ (by linarith : 1 ≤ (N:ℝ)) (by decide : 2 ≤ 4)
    nlinarith only [upper,this,mul_le_mul_of_nonneg_right n2 (Nat.cast_nonneg (α := ℝ) N),n2]
  have rate := lawRate_compare (by linarith : (1:ℝ)<N) (by linarith : 1<T) hl nt n4
  apply (ht R).trans
  linarith only [mul_le_mul_of_nonneg_left rate hC]

open scoped Asymptotics in
theorem joint_rectangle_discrepancy {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0 < a i) :
    (fun T : ℝ ↦ ⨆ R : Fin d → AxisInterval, |empiricalRect a (primes3 ⌊T⌋₊) R - haarRect a R|)
      =O[atTop] lawRate := by
  obtain ⟨C,hC,h⟩ := joint_rectangle_rate a ha
  have : Nonempty (Fin d → AxisInterval) := ⟨fun _ ↦ ⟨none,none⟩⟩
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [h] with T ht
  let f (R : Fin d → AxisInterval) := |empiricalRect a (primes3 ⌊T⌋₊) R - haarRect a R|
  have hb : BddAbove (Set.range f) := ⟨C*lawRate T,Set.forall_mem_range.mpr ht⟩
  let R₀ : Fin d → AxisInterval := fun _ ↦ ⟨none,none⟩
  have hnon : 0 ≤ iSup f := (abs_nonneg _).trans (le_ciSup hb R₀)
  change ‖iSup f‖ ≤ C*‖lawRate T‖
  rw [Real.norm_eq_abs,abs_of_nonneg hnon,Real.norm_eq_abs]
  exact (ciSup_le ht).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC)

end CommonPrime
