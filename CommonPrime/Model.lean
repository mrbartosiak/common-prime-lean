module

public import CommonPrime.Orthogonality
public import CommonPrime.Energy

@[expose] public section
noncomputable section
namespace CommonPrime
open MeasureTheory Filter Set Submodule
open scoped Topology Real

theorem mode_summable {a : ℕ} (ha : 0 < a) : Summable (fun i ↦ mode a (i+1)) := by
  let v (i : ℕ) := mode a (i+1)
  let V (i : ℕ) := Submodule.span ℝ ({v i} : Set ModelL2)
  have ho : OrthogonalFamily ℝ (fun i ↦ V i) (fun i ↦ (V i).subtypeₗᵢ) := by
    apply OrthogonalFamily.of_pairwise
    intro i j hij
    apply isOrtho_span.mpr
    simp only [Set.mem_singleton_iff, forall_eq]
    simpa [v, hij] using inner_mode (a := a) (m := i+1) (n := j+1) ha (by omega) (by omega)
  let w (i : ℕ) : V i := ⟨v i, Submodule.mem_span_singleton_self _⟩
  apply (ho.summable_iff_norm_sq_summable w).mpr
  apply Summable.of_nonneg_of_le (fun i ↦ sq_nonneg _) _ (weight_energy.comp_injective Nat.succ_injective)
  intro i
  change ‖mode a (i+1)‖^2 ≤ weight (i+1)^2
  rw [← real_inner_self_eq_norm_sq, inner_mode ha (by omega) (by omega)]
  split_ifs <;> nlinarith [sq_nonneg (weight (i+1))]

def centered (a : ℕ) : ModelL2 := ∑' i : ℕ, mode a (i+1)
def prefixL (a H : ℕ) : ModelL2 := ∑ i ∈ Finset.range H, mode a (i+1)
theorem centered_tendsto {a : ℕ} (ha : 0 < a) :
    Tendsto (prefixL a) atTop (𝓝 (centered a)) := (mode_summable ha).hasSum.tendsto_sum_nat

theorem prefix_ae (a H : ℕ) : ⇑(prefixL a H) =ᵐ[phaseLaw] centeredPrefix a H := by
  apply (Lp.coeFn_finsetSum _ _).trans
  filter_upwards [ae_all_iff.mpr (fun i : ℕ ↦
    (termMap a (i+1)).coeFn_toLp (p := 2) (𝕜 := ℝ) phaseLaw)] with u hu
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hu i

def squareTerm (a n : ℕ) : ℝ :=
  {m : ℕ | IsSquare (a*m)}.indicator weight n * Real.cos (-(3*π/4))
def mean (a : ℕ) : ℝ := ∑' i : ℕ, squareTerm a (i+1)
def meanPrefix (a H : ℕ) : ℝ := ∑ i ∈ Finset.range H, squareTerm a (i+1)
theorem mean_tendsto {a : ℕ} (ha : 0 < a) :
    Tendsto (meanPrefix a) atTop (𝓝 (mean a)) := by
  have hs : Summable ({m : ℕ | IsSquare (a*m)}.indicator weight) :=
    summable_subtype_iff_indicator.mp (square_weight_summable ha)
  exact ((hs.mul_right _).comp_injective Nat.succ_injective).hasSum.tendsto_sum_nat

def oneL : ModelL2 := ContinuousMap.toLp 2 phaseLaw ℝ (1 : C(Phases,ℝ))
def W (a : ℕ) (u : Phases) : ℝ := mean a + centered a u

theorem full_tendsto {a : ℕ} (ha : 0 < a) :
    Tendsto (fun H ↦ meanPrefix a H • oneL + prefixL a H) atTop
      (𝓝 (mean a • oneL + centered a)) :=
  ((mean_tendsto ha).smul tendsto_const_nhds).add (centered_tendsto ha)

private def tr : ModelL2 → ModelL2 := Lp.compMeasurePreserving shift shift_preserves
private theorem tr_cont : Continuous tr :=
  (Lp.isometry_compMeasurePreserving (E := ℝ) (p := 2) shift_preserves).continuous

private theorem translated_prefix (a H : ℕ) :
    ⇑(tr (prefixL a H)) =ᵐ[phaseLaw] centeredPrefix a H ∘ shift :=
  (Lp.coeFn_compMeasurePreserving _ _).trans
    (shift_preserves.quasiMeasurePreserving.ae_eq_comp (prefix_ae a H))

theorem even_centered_shift (j : ℕ) (hj : 0 < j) :
    (⇑(centered (2*j)) ∘ shift) =ᵐ[phaseLaw] ⇑(centered (2*j)) := by
  have h := centered_tendsto (a := 2*j) (by omega)
  have hE (H : ℕ) : tr (prefixL (2*j) H) = prefixL (2*j) H := by
    apply Lp.ext
    apply (translated_prefix _ _).trans
    exact (EventuallyEq.of_eq (funext (evenPrefix_shift j H))).trans (prefix_ae _ _).symm
  have heq : tr (centered (2*j)) = centered (2*j) :=
    tendsto_nhds_unique ((tr_cont.tendsto _).comp h) (by simpa only [Function.comp_def,hE] using h)
  exact (Lp.coeFn_compMeasurePreserving _ shift_preserves).symm.trans (EventuallyEq.of_eq
    (congrArg (fun z : ModelL2 ↦ (z : Phases → ℝ)) heq))

def signal (u : Phases) : ℝ := b * centered 2 u
def residual (u : Phases) : ℝ := centered 1 u - signal u

theorem residual_shift : residual ∘ shift =ᵐ[phaseLaw] -residual := by
  have hP (H : ℕ) : tr (prefixL 1 H) = (2*b) • prefixL 2 (H/2) - prefixL 1 H := by
    apply Lp.ext
    filter_upwards [translated_prefix 1 H, prefix_ae 1 H, prefix_ae 2 (H/2),
      Lp.coeFn_sub ((2*b) • prefixL 2 (H/2)) (prefixL 1 H),
      Lp.coeFn_smul (2*b) (prefixL 2 (H/2))] with u ht hx hy hs hb
    rw [ht,hs,Pi.sub_apply,hb,Pi.smul_apply,smul_eq_mul,hx,hy]
    have h := finite_split H (shift u)
    have h₂ : centeredPrefix 2 (H/2) (shift u) = centeredPrefix 2 (H/2) u :=
      evenPrefix_shift 1 _ _
    rw [h₂,oddPrefix_shift] at h
    change centeredPrefix 1 H (shift u) = _
    linarith only [h, finite_split H u]
  have hdiv : Tendsto (fun H : ℕ ↦ H/2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k ↦ ⟨2*k,fun H h ↦ by omega⟩
  have lim₁ := centered_tendsto (a := 1) (by decide)
  have lim₂ := (centered_tendsto (a := 2) (by decide)).comp hdiv
  have he : tr (centered 1) = (2*b) • centered 2 - centered 1 :=
    tendsto_nhds_unique ((tr_cont.tendsto _).comp lim₁)
      (by simpa only [Function.comp_def,hP] using (lim₂.const_smul (2*b)).sub lim₁)
  have hcoe := Lp.coeFn_compMeasurePreserving (centered 1) shift_preserves
  change ⇑(tr (centered 1)) =ᵐ[phaseLaw] _ at hcoe
  rw [he] at hcoe
  filter_upwards [hcoe, Lp.coeFn_sub ((2*b) • centered 2) (centered 1),
    Lp.coeFn_smul (2*b) (centered 2), even_centered_shift 1 (by decide)] with u h₁ hs hb h₂
  change centered 2 (shift u) = centered 2 u at h₂
  change centered 1 (shift u) - b*centered 2 (shift u) = -(centered 1 u - b*centered 2 u)
  simp only [Function.comp_apply] at h₁
  rw [← h₁,hs,Pi.sub_apply,hb,Pi.smul_apply,smul_eq_mul,h₂]; ring

end CommonPrime
