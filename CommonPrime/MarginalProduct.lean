module

public import CommonPrime.MarginalBlocks
public import CommonPrime.SmallCharacteristic
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

theorem norm_charFun_fullValue (a H : ℕ) (u : ℝ) :
    ‖charFun (phaseLaw.map (fullValue a H)) u‖ =
      ∏ c ∈ normLabels a H, ‖charFun (haar₁.map (circleBlock a H c)) u‖ := by
  let X (c : Label) (ω : Phases) := circleBlock a H c (ω c)
  let F (ω : Phases) := ∑ c ∈ normLabels a H, X c ω
  have mX (c : Label) : Measurable (X c) :=
    (circleBlock_continuous a H c).measurable.comp (measurable_pi_apply c)
  have mF : Measurable F := Finset.measurable_fun_sum _ fun c _ ↦ mX c
  have hX : iIndepFun X phaseLaw :=
    iIndepFun_infinitePi (fun c ↦ (circleBlock_continuous a H c).measurable)
  have law (c : Label) : phaseLaw.map (X c) = haar₁.map (circleBlock a H c) := by
    have hh := measurePreserving_eval_infinitePi (fun _ : Label ↦ haar₁) c
    rw [← hh.map_eq,Measure.map_map (circleBlock_continuous a H c).measurable hh.measurable]
    rfl
  have mapF : phaseLaw.map (fullValue a H) = (phaseLaw.map F).map (meanPrefix a H + ·) := by
    rw [Measure.map_map (by fun_prop) mF]
    exact congrArg (Measure.map · phaseLaw) (funext (fullValue_blocks a H))
  rw [mapF,charFun_map_const_add,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one]
  have prod := (hX.restrict (normLabels a H)).charFun_map_fun_finsetSum_eq_prod
    (fun c _ ↦ (mX c).aemeasurable)
  change charFun (phaseLaw.map F) = _ at prod
  simp only [prod,Finset.prod_apply,norm_prod,law]

theorem fullValue_charFun_tendsto {a : ℕ} (ha : 0 < a) (u : ℝ) :
    Tendsto (fun H ↦ charFun (phaseLaw.map (fullValue a H)) u) atTop
      (𝓝 (charFun (phaseLaw.map (W a)) u)) := by
  have h := tendstoInMeasure_of_tendsto_Lp (full_tendsto ha)
  have one := (1 : C(Phases,ℝ)).coeFn_toLp (p := 2) (𝕜 := ℝ) phaseLaw
  have he (m : ℝ) (z : ModelL2) : ⇑(m • oneL+z) =ᵐ[phaseLaw] fun ω ↦ m+z ω := by
    filter_upwards [Lp.coeFn_add (m • oneL) z,Lp.coeFn_smul m oneL,one] with ω h₁ h₂ h₃
    change oneL ω = 1 at h₃
    simp only [h₁,Pi.add_apply,h₂,Pi.smul_apply,smul_eq_mul,h₃,mul_one]
  have hfin H : ⇑(meanPrefix a H • oneL+prefixL a H) =ᵐ[phaseLaw] fullValue a H := by
    filter_upwards [he (meanPrefix a H) (prefixL a H),prefix_ae a H] with ω h₁ h₂
    exact h₁.trans (congrArg (meanPrefix a H+·) h₂)
  exact ((h.congr hfin (he (mean a) (centered a))).tendstoInDistribution
    (fun H ↦ (Lp.stronglyMeasurable _).aemeasurable.congr (hfin H))).tendsto_charFun u

/-- Each selected fresh prime bounds a separate Haar factor even after the
original-norm truncation tends to infinity. -/
theorem marginal_prime_contraction {a : ℕ} (ha : 0 < a) (P : Finset ℕ)
    (hp : ∀ q ∈ P, q.Prime ∧ a < q) (u v : ℝ)
    (hsmall : ∀ q (hq : q ∈ P), ∀ H t, |u*circleBlock a H (label (a*q)
      (fresh_prime_radical ha (hp q hq).1 (hp q hq).2)) t| ≤ 1)
    (hvar : ∀ q ∈ P, v ≤ weight q^2/2) :
    ‖charFun (phaseLaw.map (W a)) u‖ ≤ Real.exp (-(P.card*u^2*v)/4) := by
  let e : P ↪ Label := ⟨fun q ↦ label (a*q) (fresh_prime_radical ha (hp q q.2).1 (hp q q.2).2),
    fun q r h ↦ Subtype.ext (fresh_prime_labels_injective ha (hp q q.2).1 (hp r r.2).1
      (congrArg Subtype.val h))⟩
  let S := (univ : Finset P).map e
  apply le_of_tendsto (fullValue_charFun_tendsto ha u).norm
  filter_upwards [eventually_ge_atTop (P.sup id)] with H hH
  have qH (q : P) : (q:ℕ) ≤ H := (Finset.le_sup (f := id) q.2).trans hH
  have subs : S ⊆ normLabels a H := by
    intro c hc
    obtain ⟨q,_,rfl⟩ := Finset.mem_map.mp hc
    exact normLabel_mem (mem_Ioc.mpr ⟨(hp q q.2).1.pos,qH q⟩) (fresh_prime_radical ha (hp q q.2).1 (hp q q.2).2)
  let f (c : Label) := ‖charFun (haar₁.map (circleBlock a H c)) u‖
  have f1 (c : Label) : f c ≤ 1 := by
    exact norm_charFun_le_one u
  rw [norm_charFun_fullValue]
  change ∏ c ∈ normLabels a H, f c ≤ _
  rw [← Finset.prod_sdiff subs]
  calc
    _ ≤ 1*(∏ c ∈ S, f c) := by
      apply mul_le_mul_of_nonneg_right (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun c _ ↦ f1 c))
        (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))
    _ = ∏ q : P, f (e q) := by simp [S]
    _ ≤ ∏ _q : P, Real.exp (-(u^2*v)/4) := by
      apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      intro q _
      apply (circle_char_contraction _ (circleBlock_continuous ..) (circleBlock_mean ha ..) u
        (hsmall q q.2 H)).trans
      apply Real.exp_le_exp.mpr
      have hh := (hvar q q.2).trans (prime_circleBlock_second ha (hp q q.2).1 (hp q q.2).2 (qH q))
      nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg u)]
    _ = _ := by rw [Finset.prod_const,← Real.exp_nat_mul]; simp; ring_nf

end CommonPrime
