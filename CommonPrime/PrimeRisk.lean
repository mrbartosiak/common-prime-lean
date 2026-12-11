module

public import CommonPrime.Prediction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.LSeries.WeakPNT

@[expose] public section
noncomputable section
namespace CommonPrime
open MeasureTheory Filter Set Finset
open scoped Real Topology

def primes3 (T : ℕ) := (range (T+1)).filter (fun p ↦ p.Prime ∧ p%4 = 3)
def primeAverage (T : ℕ) (f : ℕ → ℝ) : ℝ := (∑ p ∈ primes3 T, f p) / (primes3 T).card
def sampled (T : ℕ) (f : ℕ → ℝ) : EuclideanSpace ℝ (primes3 T) :=
  (Real.sqrt ((primes3 T).card : ℝ))⁻¹ • WithLp.toLp 2 (fun p ↦ f p.val)

theorem sample_sq (T : ℕ) (f : ℕ → ℝ) :
    ‖sampled T f‖^2 = primeAverage T (fun p ↦ (f p)^2) := by
  rw [sampled,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
    Real.sq_sqrt (by positivity),EuclideanSpace.real_norm_sq_eq]
  change _ * (∑ p : primes3 T, (f p.val)^2) = _
  rw [Finset.sum_coe_sort (primes3 T) (fun p ↦ f p^2)]; simp [primeAverage,div_eq_inv_mul]

/-- Squared radius Q; every integer lattice point on the circumference is included. -/
def closedCount (Q : ℕ) := Nat.card {z : ℤ × ℤ // z.1^2 + z.2^2 ≤ (Q : ℤ)}
def diskError (a p : ℕ) : ℝ :=
  (closedCount (a*p^2) - π*(a*p^2)) / Real.sqrt (p*Real.sqrt a)

def primePhases (p : ℕ) : Phases := fun c ↦ ((p*Real.sqrt c.val : ℝ) : Circle₁)
def fullValue (a H : ℕ) (u : Phases) := meanPrefix a H + centeredPrefix a H u
def diskPrefix (a H p : ℕ) := fullValue a H (primePhases p)

theorem diskPrefix_formula (a H p : ℕ) :
    diskPrefix a H p = ∑ i ∈ range H,
      weight (i+1) * Real.cos (2*π*p*Real.sqrt (a*(i+1) : ℕ)-3*π/4) := by
  unfold diskPrefix fullValue meanPrefix centeredPrefix
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let m := a*(i+1)
  have he : (harmonic m : ℝ)^2 * radical m = (m : ℝ) := by exact_mod_cast (parts_spec m).1
  have hr : Real.sqrt (m : ℝ) = harmonic m * Real.sqrt (radical m : ℝ) := by
    rw [← he,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  change squareTerm a (i+1) + weight (i+1)*centeredWave m (primePhases p) =
    weight (i+1)*Real.cos (2*π*p*Real.sqrt (m:ℝ)-3*π/4)
  by_cases hs : IsSquare m
  · have hc := (parts_spec m).2.2.mpr hs
    have hv : IsSquare (a*(i+1)) := hs
    rw [squareTerm,Set.indicator_of_mem hv,centeredWave, dite_eq_right (by omega : ¬1 < radical m)]
    rw [mul_zero,add_zero]
    change weight (i+1)*_ = weight (i+1)*Real.cos (2*π*p*Real.sqrt (m:ℝ)-3*π/4)
    rw [hr,hc]; push_cast; simp only [Real.sqrt_one,mul_one]
    congr 1
    convert (Real.cos_add_nat_mul_two_pi (-(3*π/4)) (p*harmonic m)).symm using 2; push_cast; ring
  · have hc : 1 < radical m := by
      have := (parts_spec m).2.1.ne_zero
      have := mt (parts_spec m).2.2.mp hs; omega
    have hv : ¬IsSquare (a*(i+1)) := hs
    rw [squareTerm,Set.indicator_of_notMem hv,zero_mul,zero_add,centeredWave,dite_eq_left hc]
    rw [primePhases,wave_coe]
    change weight (i+1)*Real.cos _ = weight (i+1)*Real.cos (2*π*p*Real.sqrt (m:ℝ)-3*π/4)
    rw [hr]; congr 2; simp only [label]; ring

def affineError (c : ℝ) (p : ℕ) := diskError 1 p - mean 1 - c*(diskError 2 p - mean 2)
def affinePrefix (c : ℝ) (H : ℕ) (u : Phases) :=
  fullValue 1 H u - mean 1 - c*(fullValue 2 H u - mean 2)
def affineL (c : ℝ) (H : ℕ) : ModelL2 :=
  (meanPrefix 1 H • oneL + prefixL 1 H - mean 1 • oneL) -
    c • (meanPrefix 2 H • oneL + prefixL 2 H - mean 2 • oneL)

theorem affine_tendsto (c : ℝ) : Tendsto (affineL c) atTop (𝓝 (centered 1 - c • centered 2)) := by
  have h (a : ℕ) (ha : 0 < a) := (full_tendsto ha).sub_const (mean a • oneL)
  unfold affineL; simpa only [add_sub_cancel_left] using (h 1 (by decide)).sub ((h 2 (by decide)).const_smul c)

theorem affine_ae (c : ℝ) (H : ℕ) : ⇑(affineL c H) =ᵐ[phaseLaw] affinePrefix c H := by
  unfold affineL
  grw [Lp.coeFn_sub, Lp.coeFn_smul, Lp.coeFn_sub, Lp.coeFn_sub, Lp.coeFn_add,
    Lp.coeFn_add, Lp.coeFn_smul, Lp.coeFn_smul, Lp.coeFn_smul, Lp.coeFn_smul]
  filter_upwards [prefix_ae 1 H,prefix_ae 2 H,(1 : C(Phases,ℝ)).coeFn_toLp (p := 2)
    (𝕜 := ℝ) phaseLaw] with u h₁ h₂ ho
  change oneL u = 1 at ho
  simp [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,affinePrefix,fullValue,ho,h₁,h₂]

theorem norm_sq_model (f : ModelL2) : ‖f‖^2 = ∫ u, (f u)^2 ∂phaseLaw := by
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  simp [sq]

/-- The portion of finite-prefix equidistribution used by the affine-risk proof. -/
def PrefixTest (c : ℝ) : Prop := ∀ H, Tendsto (fun T ↦ primeAverage T
  (fun p ↦ (affinePrefix c H (primePhases p))^2)) atTop
  (𝓝 (∫ u, (affinePrefix c H u)^2 ∂phaseLaw))

/-- The qualitative content of the cumulative mean-square tail in Appendix A.
The cutoff is chosen before the prime limit. -/
def SharpTail (a : ℕ) : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ H in atTop, ∀ᶠ T in atTop,
  ‖sampled T (fun p ↦ diskError a p - diskPrefix a H p)‖ < ε

private theorem fixed_rms (c : ℝ) (h : PrefixTest c) (H : ℕ) : Tendsto
    (fun T ↦ ‖sampled T (fun p ↦ affinePrefix c H (primePhases p))‖) atTop
    (𝓝 ‖affineL c H‖) := by
  have he : (∫ u, (affinePrefix c H u)^2 ∂phaseLaw) = ‖affineL c H‖^2 := by
    rw [norm_sq_model]; apply integral_congr_ae
    filter_upwards [affine_ae c H] with u hu; rw [hu]
  have hh := (h H).sqrt
  simp_rw [← sample_sq,he,Real.sqrt_sq (norm_nonneg _)] at hh
  exact hh

private theorem sample_diff (c : ℝ) (H T : ℕ) :
    |‖sampled T (affineError c)‖ - ‖sampled T (fun p ↦ affinePrefix c H (primePhases p))‖| ≤
      ‖sampled T (fun p ↦ diskError 1 p - diskPrefix 1 H p)‖ +
      |c| * ‖sampled T (fun p ↦ diskError 2 p - diskPrefix 2 H p)‖ := by
  apply (abs_norm_sub_norm_le ..).trans
  have he : sampled T (affineError c) - sampled T (fun p ↦ affinePrefix c H (primePhases p)) =
      sampled T (fun p ↦ diskError 1 p - diskPrefix 1 H p) -
      c • sampled T (fun p ↦ diskError 2 p - diskPrefix 2 H p) := by
    ext p; simp [sampled,affineError,affinePrefix,diskPrefix]; ring
  rw [he,← Real.norm_eq_abs,← norm_smul]
  exact norm_sub_le ..

theorem prime_risk_of_tail_and_prefix (c : ℝ) (h₁ : SharpTail 1) (h₂ : SharpTail 2)
    (hfix : PrefixTest c) : Tendsto (fun T ↦ primeAverage T (fun p ↦ affineError c p ^ 2))
      atTop (𝓝 (‖centered 1 - c • centered 2‖^2)) := by
  simp_rw [← sample_sq]
  apply Filter.Tendsto.pow _ 2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(4*(1+|c|))
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hbudget : (1+|c|)*δ = ε/4 := by dsimp [δ]; field_simp
  obtain ⟨H,ht₁,ht₂,hl⟩ := ((h₁ δ hd).and ((h₂ δ hd).and
    (Metric.tendsto_nhds.mp (affine_tendsto c).norm (ε/4) (by positivity)))).exists
  filter_upwards [ht₁,ht₂, Metric.tendsto_nhds.mp (fixed_rms c hfix H) (ε/4)
    (by positivity)] with T hT₁ hT₂ hfixT
  have hh := sample_diff c H T
  rw [Real.dist_eq] at hl hfixT ⊢
  have he := abs_add_le (‖sampled T (affineError c)‖ -
    ‖sampled T (fun p ↦ affinePrefix c H (primePhases p))‖)
    (‖sampled T (fun p ↦ affinePrefix c H (primePhases p))‖ - ‖affineL c H‖)
  have he' := abs_add_le (‖sampled T (affineError c)‖ - ‖affineL c H‖)
    (‖affineL c H‖ - ‖centered 1 - c • centered 2‖)
  simp only [sub_add_sub_cancel] at he he'
  nlinarith only [he,he',hh,hT₁,mul_le_mul_of_nonneg_left hT₂.le (abs_nonneg c),
    hbudget,hfixT,hl,hε]

/-- Finite-dimensional equidistribution in its cylinder-function formulation. -/
def FinitePhaseEquidistribution : Prop := ∀ (s : Finset Label) (f : C(Phases,ℝ)),
  (∀ u v : Phases, (∀ c ∈ s, u c = v c) → f u = f v) →
  Tendsto (fun T ↦ primeAverage T (fun p ↦ f (primePhases p))) atTop (𝓝 (∫ u, f u ∂phaseLaw))

private def prefixLabels (a H : ℕ) : Finset Label :=
  (range H).biUnion fun i ↦ if h : 1 < radical (a*(i+1)) then {label _ h} else ∅

private theorem prefix_agrees {a H : ℕ} {u v : Phases}
    (h : ∀ c ∈ prefixLabels a H, u c = v c) : centeredPrefix a H u = centeredPrefix a H v := by
  apply sum_congr rfl
  intro i hi
  unfold term centeredWave
  split_ifs with hc
  · rw [h _ (mem_biUnion.mpr ⟨i,hi,by simp [hc]⟩)]
  · rfl

theorem prefixTest_of_equidistribution (he : FinitePhaseEquidistribution) (c : ℝ) : PrefixTest c := by
  intro H
  have hc (a : ℕ) : Continuous (centeredPrefix a H) := by
    exact continuous_finsetSum _ (fun i _ ↦ (termMap a (i+1)).continuous)
  let f : C(Phases,ℝ) := ⟨fun u ↦ affinePrefix c H u ^ 2, by unfold affinePrefix fullValue; fun_prop⟩
  apply he (prefixLabels 1 H ∪ prefixLabels 2 H) f
  intro u v huv
  have hx := prefix_agrees (a := 1) (H := H) (u := u) (v := v)
    (fun k hk ↦ huv k (mem_union_left _ hk))
  have hy := prefix_agrees (a := 2) (H := H) (u := u) (v := v)
    (fun k hk ↦ huv k (mem_union_right _ hk))
  simp only [f,ContinuousMap.coe_mk,affinePrefix,fullValue,hx,hy]

/-- Corollary 2, with its two analytic inputs stated for the actual primes. -/
theorem two_prime_risks (h₁ : SharpTail 1) (h₂ : SharpTail 2) (h : FinitePhaseEquidistribution) :
    Tendsto (fun T ↦ primeAverage T (fun p ↦ (diskError 1 p - mean 1)^2)) atTop
      (𝓝 (‖centered 1‖^2)) ∧
    Tendsto (fun T ↦ primeAverage T (fun p ↦ affineError b p ^ 2)) atTop
      (𝓝 (∫ u, residual u^2 ∂phaseLaw)) := by
  constructor
  · simpa [affineError] using prime_risk_of_tail_and_prefix 0 h₁ h₂ (prefixTest_of_equidistribution h 0)
  · have hn : ‖centered 1 - b • centered 2‖^2 = ∫ u, residual u^2 ∂phaseLaw := by
      rw [norm_sq_model]; apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (centered 1) (b • centered 2),Lp.coeFn_smul b (centered 2)]
        with u hs hb
      simp only [hs,hb,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,residual,signal]
    rw [← hn]
    exact prime_risk_of_tail_and_prefix b h₁ h₂ (prefixTest_of_equidistribution h b)

end CommonPrime
