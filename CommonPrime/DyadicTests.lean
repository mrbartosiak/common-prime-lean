module

public import CommonPrime.TestApproximation
public import CommonPrime.FamilyFourierBox
public import CommonPrime.FamilyPenalties
public import CommonPrime.CumulativeRate

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset Filter PrimeSum
open scoped Topology

private theorem spectral_cont {s : Finset ℕ} {hs : GoodLabels s} {V M : ℝ} {f : Phases → ℝ}
    (hf : SpectralBound hs V M (fun ω ↦ (f ω:ℂ))) : Continuous f := by
  obtain ⟨ι,S,v,b,_,_,he⟩ := hf
  have hh : Continuous (fun ω ↦ ∑ i ∈ S, b i*phaseCharacter hs (v i) ω) :=
    continuous_finsetSum _ (fun i _ ↦ continuous_const.mul (phaseCharacter_continuous hs _))
  rw [← funext he] at hh
  exact Complex.continuous_re.comp hh

private theorem expectation_near {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {e : ℝ} (h : ∀ ω, |f ω-g ω| ≤ e) : |(∫ ω, f ω ∂μ)-∫ ω, g ω ∂μ| ≤ e := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (ae_of_all _ (fun ω ↦ (Real.norm_eq_abs (f ω-g ω)).trans_le (h ω)))

private theorem finite_test_transfer {s : Finset ℕ} (hs : GoodLabels s) {d : ℕ}
    (R : Fin d → AxisInterval) (k : ℝ) {r B V : ℝ} (hr : 0<r) (hB : 0<B) (hV : 0 ≤ V)
    (H : ℕ) (hH : 0<H) (X : Fin d → Phases → ℝ) (mX : ∀ i, Measurable (X i))
    (hX : ∀ i, SpectralBound hs V B (fun ω ↦ (X i ω:ℂ))) {P : Finset ℕ} (hP : P.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hc : ∀ v : s → ℤ, (∃ i, v i ≠ 0) → radicalHeight v ≤ d*((H^4:ℕ)*V) →
      ‖(∑ p ∈ P, osc (p*radicalFrequency v))/(P.card:ℂ)‖ ≤ δ) :
    let F (ω : Phases) := rectangleRamp R k r (fun i ↦ X i ω)
    |(∫ p, F (primePhases p) ∂(Measure.uniformOfFinset P)) - ∫ ω, F ω ∂phaseLaw| ≤
      2*d*(8*B/(r*(H:ℝ)^2))+(2:ℝ)^(d*H^4)*δ := by
  let F (ω : Phases) := rectangleRamp R k r (fun i ↦ X i ω)
  let μ := Measure.uniformOfFinset P
  have : IsProbabilityMeasure μ := finiteSample_prob hP
  obtain ⟨G,hspec,hG⟩ := rectangle_polynomial hs R k hr hB hV H hH X hX
  have prime := hspec.transfer P hP hδ hc
  have eq : ‖(∑ p ∈ P,(G (primePhases p):ℂ))/(P.card:ℂ)-(∫ ω, (G ω:ℂ) ∂phaseLaw)‖ =
      |(∫ p, G (primePhases p) ∂μ)-∫ ω, G ω ∂phaseLaw| := by
    rw [integral_finiteSample _ hP,integral_complex_ofReal,← Complex.ofReal_sum]
    rw [smul_eq_mul,← div_eq_inv_mul,← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
  rw [eq] at prime
  have hi := expectation_near (μ := μ) (finiteSample_integrable _ hP) (finiteSample_integrable _ hP)
    (fun p ↦ hG (primePhases p))
  have hg : Integrable G phaseLaw := (spectral_cont hspec).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := expectation_near hg (rectangleRamp_integrable R k r (Measurable.of_eval mX)) hG
  change |(∫ p, F (primePhases p) ∂μ)-∫ ω, F ω ∂phaseLaw| ≤ _
  change |(∫ p, G (primePhases p) ∂μ)-∫ p, F (primePhases p) ∂μ| ≤ _ at hi
  change |(∫ ω, G ω ∂phaseLaw)-∫ ω, F ω ∂phaseLaw| ≤ _ at he
  rw [abs_le] at hi he prime ⊢
  constructor <;> linarith

/-- Comparison of all smoothed rectangle tests on the growing prefix of a
fixed family. All constants are independent of every rectangle endpoint. -/
theorem dyadic_rectangle_tests {d : ℕ} (a : Fin d → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ (R : Fin d → AxisInterval) k,
      let H := lawNormCutoff d Z
      let F (ω : Phases) := rectangleRamp R k (faceWidth H) (fun i ↦ fullValue (a i) H ω)
      |(∫ p, F (primePhases p) ∂(Measure.uniformOfFinset (dyadicPrimes3 Z))) - ∫ ω, F ω ∂phaseLaw| ≤
        C*faceWidth H := by
  obtain ⟨C,hC,hw⟩ := weight_bound_joint
  have weightC (n : ℕ) (hn : 0 < n) : weight n ≤ C :=
    (hw n).trans (mul_le_of_le_one_right hC (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast hn) (by norm_num)))
  let B0 := 2*C+1
  let J := 360*(Real.log 2)⁻¹
  have Bp : 0 < B0 := by dsimp [B0]; linarith
  have J0 : 0 ≤ J := by dsimp [J]; positivity
  refine ⟨16*d*B0+J,by positivity,?_⟩
  filter_upwards [lawCutoff_tail d,lawHeight_coefficients d,full_family_prime_box a,dyadic_nonempty_large,lawHeight_polynomial 1 le_rfl 1,
    loglogSize_atTop.eventually_ge_atTop 1] with Z hH hmass hchar hP htR ht
  intro R k
  let H := lawNormCutoff d Z
  let r := faceWidth H
  let V := familyModeHeight a H
  let D := lawHeight Z
  have H0 : (0:ℝ)<H := by exact_mod_cast hH.1
  have H1 : (1:ℝ) ≤ H := by exact_mod_cast hH.1
  have rp : 0<r := Real.rpow_pos_of_pos H0 _
  have V0 : 0 ≤ V := by dsimp [V,familyModeHeight]; positivity
  have DR : (H:ℝ) ≤ D := (lawNormCutoff_le_size d Z (by linarith)).trans (by simpa using htR)
  have D1 : (1:ℝ) ≤ D := H1.trans DR
  have Dp : (0:ℝ)<D := by linarith
  have hs (i : Fin d) : SpectralBound (familyLabels_good a H) V (B0*H) (fun ω ↦ (fullValue (a i) H ω:ℂ)) :=
    (fullValue_spectral a H i hC weightC).mono le_rfl (by dsimp [B0]; nlinarith only [H0])
  have result := finite_test_transfer (familyLabels_good a H) R k rp (mul_pos Bp H0) V0 H hH.1
    (fun i ↦ fullValue (a i) H) (fun i ↦ (fullValue_cont ..).measurable) hs hP
    (by positivity : 0 ≤ J/(D:ℝ)^9) (fun v hv hheight ↦ hchar v hv (fun c ↦
      (coefficient_le_radicalHeight (familyLabels_good a H) v c).trans (hheight.trans (by
        unfold familyBoxRadius; push_cast; dsimp only [V]; rw [← mul_assoc]; gcongr; linarith))))
  apply result.trans
  have err : 8*(B0*H)/(r*(H:ℝ)^2) ≤ 8*B0*r := by
    rw [div_le_iff₀ (by positivity)]
    have w := mul_le_mul_of_nonneg_left (faceWidth_size (H := H) hH.1) (show 0 ≤ 8*B0*H by positivity)
    change 8*(B0*H) ≤ 8*B0*r*(r*(H:ℝ)^2)
    change _ ≤ _ at w
    dsimp only [r]; linarith only [w]
  have invH : (H:ℝ)⁻¹ ≤ r := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le H1 (by norm_num)
  have saving : (2:ℝ)^(d*H^4)*(J/(D:ℝ)^9) ≤ J*r := by
    calc
      _ ≤ (D:ℝ)*(J/(D:ℝ)^9) := mul_le_mul_of_nonneg_right hmass (by positivity)
      _ ≤ J/H := by
        rw [le_div_iff₀ H0]; field_simp [Dp.ne']
        have hp := DR.trans (le_self_pow₀ D1 (by decide : 8 ≠ 0))
        linarith only [mul_le_mul_of_nonneg_left hp J0]
      _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
  linarith only [mul_le_mul_of_nonneg_left err (by positivity : 0≤2*(d:ℝ)),saving]

end CommonPrime
