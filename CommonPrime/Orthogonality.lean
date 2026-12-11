module

public import CommonPrime.Fourier
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section
namespace CommonPrime
open MeasureTheory Filter
open scoped Real

abbrev Circle₁ := AddCircle (1 : ℝ)
abbrev haar₁ := AddCircle.haarAddCircle (T := (1 : ℝ))
abbrev ModelL2 := Lp ℝ 2 phaseLaw

private def cosine (k : ℤ) (d : ℝ) : C(Circle₁,ℝ) :=
  ⟨fun u ↦ (Complex.exp ((d : ℂ)*Complex.I)*fourier k u).re, by fun_prop⟩

private theorem cosine_coe (k : ℤ) (d t : ℝ) :
    cosine k d (t : Circle₁) = Real.cos (2*π*k*t+d) := by
  change (Complex.exp _ * fourier _ _).re = _
  rw [fourier_coe_apply, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
  congr 2; push_cast; ring

private theorem cosine_mean {k : ℤ} (hk : k ≠ 0) (d : ℝ) :
    ∫ u, cosine k d u ∂haar₁ = 0 := by
  apply integral_eq_zero_of_add_right_eq_neg (g := ((1/2/k : ℝ) : Circle₁))
  intro u
  change (Complex.exp _ * fourier _ _).re = -(_ * fourier _ _).re
  rw [fourier_add_half_inv_index hk (by norm_num : (0 : ℝ) < 1)]
  simp

private def d₀ : ℝ := -(3*π/4)
private theorem wave_eq (k : ℕ) : wave k = (cosine k d₀ : Circle₁ → ℝ) := by
  funext u; induction u using QuotientAddGroup.induction_on with
  | _ t => simp [wave_coe,cosine_coe,d₀,sub_eq_add_neg]

theorem wave_continuous (k : ℕ) : Continuous (wave k) := wave_eq k ▸ (cosine k d₀).continuous

theorem wave_mean {k : ℕ} (hk : 0 < k) : ∫ u, wave k u ∂haar₁ = 0 :=
  by rw [wave_eq]; exact cosine_mean (by exact_mod_cast hk.ne') d₀

theorem wave_pair {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ∫ u, wave k u * wave l u ∂haar₁ = if k = l then 1/2 else 0 := by
  let f := cosine ((k : ℤ) + l) (d₀+d₀)
  let g := cosine ((k : ℤ) - l) 0
  have he (u : Circle₁) : wave k u * wave l u = (1/2 : ℝ) * (f u + g u) := by
    induction u using QuotientAddGroup.induction_on with
    | _ t =>
      simp only [wave_coe, f, g, cosine_coe, Int.cast_add, Int.cast_sub, Int.cast_natCast, add_zero, d₀]
      rw [show 2*π*((k:ℝ)+l)*t+(-(3*π/4)+ -(3*π/4)) =
        (2*π*k*t-3*π/4)+(2*π*l*t-3*π/4) by ring,
        show 2*π*((k:ℝ)-l)*t = (2*π*k*t-3*π/4)-(2*π*l*t-3*π/4) by ring,
        Real.cos_add (2*π*k*t-3*π/4) (2*π*l*t-3*π/4),
        Real.cos_sub (2*π*k*t-3*π/4) (2*π*l*t-3*π/4)]; ring
  simp_rw [he]
  rw [integral_const_mul, integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hf : ∫ u, f u ∂haar₁ = 0 := cosine_mean (by omega) _
  rw [hf, zero_add]
  by_cases h : k = l
  · subst l
    have hg (u : Circle₁) : g u = 1 := by simp [g,cosine]
    simp [hg]
  · have hg : ∫ u, g u ∂haar₁ = 0 := cosine_mean (by omega) _
    simp [hg,h]

private theorem eval_integral (c : Label) {f : Circle₁ → ℝ} (hf : Continuous f) :
    ∫ u : Phases, f (u c) ∂phaseLaw = ∫ t, f t ∂haar₁ := by
  have h := measurePreserving_eval_infinitePi (fun _ : Label ↦ haar₁) c
  rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]; rfl

theorem shared_wave_pair (c d : Label) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ∫ u : Phases, wave k (u c) * wave l (u d) ∂phaseLaw =
      if c = d ∧ k = l then 1/2 else 0 := by
  by_cases h : c = d
  · subst d
    simpa using (eval_integral c ((wave_continuous k).mul (wave_continuous l))).trans
      (wave_pair hk hl)
  let F (z : Circle₁ × Circle₁) := wave k z.1 * wave l z.2
  have hF : Continuous F := ((wave_continuous k).comp continuous_fst).mul
    ((wave_continuous l).comp continuous_snd)
  have he := Measure.infinitePi_map_eval_prod (P := fun _ : Label ↦ haar₁) h
  have hm : Measurable (fun u : Phases ↦ (u c,u d)) := by fun_prop
  have hint := integral_map (μ := phaseLaw) hm.aemeasurable
    (f := F) hF.aestronglyMeasurable
  change Measure.map _ phaseLaw = _ at he
  rw [he] at hint
  change (∫ z, wave k z.1 * wave l z.2 ∂haar₁.prod haar₁) = _ at hint
  rw [integral_prod_mul, wave_mean hk, zero_mul] at hint
  simpa [h,F] using hint.symm

def termMap (a n : ℕ) : C(Phases,ℝ) :=
  ⟨term a n, by
    unfold term centeredWave
    split_ifs
    · exact continuous_const.mul ((wave_continuous _).comp (continuous_apply _))
    · exact continuous_const.mul continuous_const⟩

theorem term_mean {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    ∫ u, term a n u ∂phaseLaw = 0 := by
  simp only [term, centeredWave]
  split_ifs with h
  · have hk : 0 < harmonic (a*n) := by
      have hs := (parts_spec (a*n)).1
      by_contra! hz; simp [Nat.eq_zero_of_le_zero hz, ha.ne', hn.ne'] at hs
    rw [integral_const_mul, eval_integral _ (wave_continuous _),wave_mean hk,mul_zero]
  · simp

def mode (a n : ℕ) : ModelL2 := ContinuousMap.toLp 2 phaseLaw ℝ (termMap a n)

theorem inner_mode {a m n : ℕ} (ha : 0 < a) (hm : 0 < m) (hn : 0 < n) :
    inner ℝ (mode a m) (mode a n) =
      if m = n ∧ 1 < radical (a*n) then weight n^2/2 else 0 := by
  rw [mode, mode, ContinuousMap.inner_toLp]
  change (∫ u, term a n u * (starRingEnd ℝ) (term a m u) ∂phaseLaw) = _
  simp only [starRingEnd_apply, star_trivial, term, centeredWave]
  have hk {x : ℕ} (hx : 0 < x) : 0 < harmonic (a*x) := by
    have h := (parts_spec (a*x)).1
    by_contra! hz; simp [Nat.eq_zero_of_le_zero hz, ha.ne', hx.ne'] at h
  by_cases hn' : 1 < radical (a*n)
  · by_cases hm' : 1 < radical (a*m)
    · simp only [hn',hm',↓reduceDIte,and_true]
      simp_rw [show ∀ x y : ℝ, weight n * x * (weight m * y) =
        (weight n * weight m) * (x*y) by intros; ring]
      rw [integral_const_mul, shared_wave_pair _ _ (hk hn) (hk hm)]
      by_cases he : m = n
      · subst m; simp; ring
      · have hne : ¬ (label (a*n) hn' = label (a*m) hm' ∧ harmonic (a*n) = harmonic (a*m)) := by
          rintro ⟨hc,hh⟩
          have hc' := congrArg Subtype.val hc
          change radical (a*n) = radical (a*m) at hc'
          have he' : a*n = a*m := by rw [← (parts_spec (a*n)).1, hc', hh, (parts_spec (a*m)).1]
          exact he (Nat.eq_of_mul_eq_mul_left ha he').symm
        simp [hne,he]
    · have hne : m ≠ n := fun h ↦ hm' (h ▸ hn')
      simp [hn',hm',hne]
  · simp [hn']

end CommonPrime
