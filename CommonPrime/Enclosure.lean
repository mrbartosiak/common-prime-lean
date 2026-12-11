module

public import CommonPrime.Variance
public import CommonPrime.PrimeRisk
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
namespace CommonPrime
open MeasureTheory Filter Set Finset
open scoped Real Topology

/-- §4.1, the zeta tail strictly beyond M, at any summable real exponent. -/
theorem zeta_tail_box {d : ℝ} (hd : d < -1) {M : ℕ} (hM : 0 < M) :
    -((M+1:ℕ):ℝ)^(d+1)/(d+1) ≤ ∑' i : ℕ, ((i+M+1:ℕ):ℝ)^d ∧
    (∑' i : ℕ, ((i+M+1:ℕ):ℝ)^d) ≤ -(M:ℝ)^(d+1)/(d+1) := by
  let f (x : ℝ) := x^d
  have anti (N : ℕ) (hN : 0 < N) : AntitoneOn f (Ici (N : ℝ)) :=
    fun x hx y _ hxy ↦ Real.rpow_le_rpow_of_nonpos
      ((Nat.cast_pos.mpr hN).trans_le hx) hxy (by linarith)
  have nn (N : ℕ) : ∀ t ∈ Ioi (N : ℝ), 0 ≤ f t :=
    fun t ht ↦ Real.rpow_nonneg ((Nat.cast_nonneg N).trans ht.le) _
  have hs : Summable (fun n : ℕ ↦ f n) := Real.summable_nat_rpow.mpr hd
  have hu := (anti M hM).tsum_comp_add_le_integral M
    (integrableOn_Ioi_rpow_of_lt hd (Nat.cast_pos.mpr hM)) (nn M)
  have hl := (anti (M+1) (by omega)).integral_le_tsum_comp_add (M+1) hs (nn _)
  simp only [f, integral_Ioi_rpow_of_lt hd (Nat.cast_pos.mpr hM)] at hu
  simp only [f, integral_Ioi_rpow_of_lt hd (Nat.cast_pos.mpr (Nat.succ_pos M))] at hl
  exact ⟨hl,hu⟩

/-- The alternating beta tail after an even number of terms has positive sign. -/
theorem beta_tail_box {t : ℕ → ℝ} {β : ℝ} (ht : Antitone t)
    (hβ : Tendsto (fun n ↦ ∑ i ∈ range n, (-1:ℝ)^i*t i) atTop (𝓝 β)) (M : ℕ) :
    let s := ∑ i ∈ range (2*M), (-1:ℝ)^i*t i
    s ≤ β ∧ β ≤ s + t (2*M) := by
  refine ⟨ht.alternating_series_le_tendsto hβ M, ?_⟩
  simpa [sum_range_succ] using ht.tendsto_le_alternating_series hβ M

/-- Directed rounding of a square root after integer division, before any real coercions. -/
theorem isqrt_quot_bounds (G n : ℕ) (hn : 0 < n) :
    let t := (G^2/n^3).sqrt
    t^2*n^3 ≤ G^2 ∧ G^2 < (t+1)^2*n^3 :=
  ⟨(Nat.le_div_iff_mul_le (by positivity)).mp (Nat.sqrt_le' _),
   (Nat.div_lt_iff_lt_mul (by positivity)).mp (Nat.sqrt_lt'.mp (Nat.lt_succ_self _))⟩

theorem floor_rpow_bounds (G n : ℕ) (hn : 0 < n) :
    let t := (G^2/n^3).sqrt
    (t:ℝ) ≤ G*(n:ℝ)^(-(3/2:ℝ)) ∧ G*(n:ℝ)^(-(3/2:ℝ)) < (t:ℝ)+1 := by
  let t := (G^2/n^3).sqrt
  obtain ⟨hl,hu⟩ := isqrt_quot_bounds G n hn
  have h₁ : (t:ℝ)^2*(n:ℝ)^3 ≤ (G:ℝ)^2 := by exact_mod_cast hl
  have h₂ : (G:ℝ)^2 < ((t:ℝ)+1)^2*(n:ℝ)^3 := by exact_mod_cast hu
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hpow : ((n:ℝ)^(3/2:ℝ))^2 = (n:ℝ)^3 := by
    rw [← Real.rpow_mul_natCast hn'.le]; norm_num
  change (t:ℝ) ≤ _ ∧ _ < (t:ℝ)+1
  rw [Real.rpow_neg hn'.le, ← div_eq_mul_inv]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow,hpow]
  · apply (div_lt_iff₀ (by positivity)).mpr
    apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    rwa [mul_pow,hpow]

theorem quotient_bounds (z d : ℕ) (hd : 0 < d) :
    ((z/d : ℕ) : ℝ) ≤ (z:ℝ)/d ∧ (z:ℝ)/d < ((z/d : ℕ):ℝ)+1 := by
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr; exact_mod_cast Nat.div_mul_le_self z d
  · apply (div_lt_iff₀ (by positivity)).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (z/d))

/-- The omitted split-prime factors are controlled even if one includes all integers. -/
theorem prime_factor_excess {p : ℕ} (hp : 5 ≤ p) :
    0 ≤ 8*(p:ℝ)^3/((p:ℝ)^3-1)^2 ∧
      8*(p:ℝ)^3/((p:ℝ)^3-1)^2 ≤ 10/((p:ℝ)^3) := by
  have h : (125:ℝ) ≤ (p:ℝ)^3 := by
    calc 125 = (5:ℝ)^3 := by norm_num
         _ ≤ _ := by gcongr; exact_mod_cast hp
  constructor
  · positivity
  · rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (by linarith)]
    nlinarith only [sq_nonneg ((p:ℝ)^3-5),h]

theorem gain_ratio :
    (‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2 =
      b^2 * (S-b^2*A)/(S-A) := by
  have he := model_prediction_loss (d := 0) Fin.elim0 (g := fun _ ↦ 0)
    measurable_const (memLp_const (0:ℝ))
  have hs : (∫ u, signal u^2 ∂phaseLaw) = b^2 * ‖centered 2‖^2 := by
    simp only [signal,mul_pow,integral_const_mul,← norm_sq_model]
  simp only [sub_zero,← norm_sq_model,hs] at he
  rw [show ‖centered 1‖^2 - (∫ u, residual u^2 ∂phaseLaw) = b^2*‖centered 2‖^2 by linarith,
    ← scaled_variances.1,← scaled_variances.2]
  by_cases h : ‖centered 1‖^2 = 0
  · simp [h]
  · field_simp [Real.pi_ne_zero,h]

/-- The last rational comparison in §4.1, with the input box explicit. -/
theorem gain_box {x s a : ℝ}
    (hx : 0.353553390593 ≤ x ∧ x ≤ 0.353553390594)
    (hs : 50.15604209 ≤ s ∧ s ≤ 50.15607020)
    (ha : 20.60777736 ≤ a ∧ a ≤ 20.60777763) :
    0.5129526 < x*(s-x*a)/(s-a) ∧ x*(s-x*a)/(s-a) < 0.5129530 := by
  have hx₀ : 0 ≤ x := by linarith
  have hx₁ : 0 ≤ 1-x := by linarith
  have ha₀ : 0 ≤ a := by linarith
  have hxprod := mul_nonneg hx₀ hx₁
  have hnum := mul_nonneg hxprod ha₀
  have hd : 0 < s-a := by linarith
  have hform : x*(s-x*a)/(s-a) = x+x*(1-x)*a/(s-a) := by field_simp; ring
  rw [hform]
  constructor
  · calc
      _ < (0.353553390593:ℝ)+0.353553390593*(1-0.353553390594)*20.60777736/
        (50.15607020-20.60777736) := by norm_num
      _ ≤ _ := by gcongr <;> linarith
  · calc
      _ ≤ (0.353553390594:ℝ)+0.353553390594*(1-0.353553390593)*20.60777763/
        (50.15604209-20.60777763) := by gcongr <;> linarith
      _ < _ := by norm_num

end CommonPrime
