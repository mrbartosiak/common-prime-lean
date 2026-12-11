module

public import CommonPrime.BoxSpacing
public import CommonPrime.PrimeRisk
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory ProbabilityTheory Finset

abbrev GoodLabels (s : Finset ℕ) := ∀ c ∈ s, 1 < c ∧ Squarefree c

def phaseCharacter {s : Finset ℕ} (hs : GoodLabels s) (v : s → ℤ) (ω : Phases) : ℂ :=
  ∏ c : s, fourier (v c) (ω ⟨c.val,hs c c.2⟩)

theorem phaseCharacter_continuous {s : Finset ℕ} (hs : GoodLabels s) (v : s → ℤ) :
    Continuous (phaseCharacter hs v) :=
  continuous_finsetProd _ fun c _ ↦ (fourier (v c)).continuous.comp (continuous_apply _)

theorem phaseCharacter_zero {s : Finset ℕ} (hs : GoodLabels s) (ω : Phases) :
    phaseCharacter hs 0 ω = 1 := by simp [phaseCharacter]

theorem phaseCharacter_add {s : Finset ℕ} (hs : GoodLabels s) (v w : s → ℤ) (ω : Phases) :
    phaseCharacter hs (v+w) ω = phaseCharacter hs v ω*phaseCharacter hs w ω := by
  simp only [phaseCharacter,Pi.add_apply,fourier_add,prod_mul_distrib]

theorem phaseCharacter_prime {s : Finset ℕ} (hs : GoodLabels s) (v : s → ℤ) (p : ℕ) :
    phaseCharacter hs v (primePhases p) = osc (p*radicalFrequency v) := by
  unfold phaseCharacter primePhases radicalFrequency
  rw [mul_sum]
  have eq (c : s) : fourier (v c) (((p*Real.sqrt (c.val:ℝ)):ℝ) : Circle₁) =
      osc ((p:ℝ)*((v c:ℝ)*Real.sqrt c.val)) := by
    rw [fourier_coe_apply,osc]
    congr 1; push_cast; ring
  simp_rw [eq]
  unfold osc
  simp only [Complex.ofReal_sum,sum_mul,Complex.exp_sum]

theorem phaseCharacter_haar {s : Finset ℕ} (hs : GoodLabels s) {v : s → ℤ} (hv : ∃ c, v c ≠ 0) :
    ∫ ω, phaseCharacter hs v ω ∂phaseLaw = 0 := by
  let e (c : s) : Label := ⟨c.val,hs c c.2⟩
  let X (c : Label) (ω : Phases) := ω c
  have ind : iIndepFun X phaseLaw :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  have he : Function.Injective e := fun _ _ h ↦ Subtype.ext (congrArg (fun z : Label ↦ z.val) h)
  have hi := ind.precomp he
  change (∫ ω, ∏ c : s, fourier (v c) (X (e c) ω) ∂phaseLaw) = 0
  rw [hi.integral_fun_prod_comp (f := fun c ↦ fourier (v c)) (fun c ↦ (measurable_pi_apply (e c)).aemeasurable)
    (fun c ↦ (fourier (v c)).continuous.aestronglyMeasurable)]
  obtain ⟨c,hc⟩ := hv
  apply Finset.prod_eq_zero (mem_univ c)
  have h := measurePreserving_eval_infinitePi (fun _ : Label ↦ haar₁) (e c)
  have hmap : phaseLaw.map (Function.eval (e c)) = haar₁ := h.map_eq
  rw [← integral_map h.measurable.aemeasurable (fourier (v c)).continuous.aestronglyMeasurable,hmap]
  apply integral_eq_zero_of_add_right_eq_neg (g := ((1/2/(v c:ℝ):ℝ) : Circle₁))
  exact fun ω ↦ fourier_add_half_inv_index hc (by norm_num : (0:ℝ)<1) ω

theorem radicalHeight_add {s : Finset ℕ} (v w : s → ℤ) :
    radicalHeight (v+w) ≤ radicalHeight v+radicalHeight w := by
  unfold radicalHeight
  rw [← sum_add_distrib]
  apply sum_le_sum; intro c _
  rw [Pi.add_apply,Int.cast_add,← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le ..) (Real.sqrt_nonneg _)

end CommonPrime
