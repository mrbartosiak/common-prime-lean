module

public import CommonPrime.InertSignature
public import CommonPrime.Model
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section
noncomputable section
namespace CommonPrime
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

abbrev SignatureLabels (s : ℕ) := {c : Label // inertSignature c.val = s}
def signaturePhases (s : ℕ) (u : Phases) (c : SignatureLabels s) : Circle₁ := u c.val

private theorem signaturePhases_measurable (s : ℕ) : Measurable (signaturePhases s) :=
  Measurable.of_eval fun c ↦ measurable_pi_apply c.val

/-- Independence of all the disjoint restrictions of the original Haar product. -/
theorem signaturePhases_independent : iIndepFun signaturePhases phaseLaw := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map signaturePhases_measurable]
  let e := Equiv.sigmaFiberEquiv (fun c : Label ↦ inertSignature c.val)
  let f (u : Phases) (p : Σ s, SignatureLabels s) := u (e p)
  let curry := MeasurableEquiv.piCurry (fun s (_ : SignatureLabels s) ↦ Circle₁)
  have he : (fun u s ↦ signaturePhases s u) = curry ∘ f := rfl
  have hf : Measurable f := Measurable.of_eval fun p ↦ measurable_pi_apply (e p)
  rw [he, ← Measure.map_map curry.measurable hf]
  have hflat : phaseLaw.map f = Measure.infinitePi (fun _ : Σ s, SignatureLabels s ↦ haar₁) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Label ↦ haar₁) e.injective
  rw [hflat,Measure.infinitePi_map_piCurry (fun s (_ : SignatureLabels s) ↦ haar₁)]
  congr 1
  funext s
  exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Label ↦ haar₁)
    (Subtype.val_injective : Function.Injective (Subtype.val : SignatureLabels s → Label))).symm

abbrev signatureSpace (s : ℕ) := MeasurableSpace.comap (signaturePhases s) inferInstance

private theorem term_signature_measurable {a n : ℕ} (ha : 0 < a) (hn : 0 < n) :
    Measurable[signatureSpace (inertSignature a)] (term a n) := by
  by_cases hr : r₂ n = 0
  · have eq : term a n = fun _ ↦ 0 := by funext u; simp [term,weight,hr]
    rw [eq]; exact measurable_const
  unfold term centeredWave
  by_cases h : 1 < radical (a*n)
  · simp only [h,↓reduceDIte]
    apply measurable_const.mul
    let c : SignatureLabels (inertSignature a) :=
      ⟨label (a*n) h,signature_radical_of_represented ha.ne' hn.ne' hr⟩
    exact (wave_continuous _).measurable.comp ((measurable_pi_apply c).comp
      (Measurable.of_comap_le le_rfl : Measurable[signatureSpace (inertSignature a)]
        (signaturePhases (inertSignature a))))
  · simp [h]

/-- The full model reading factors almost surely through its own phase restriction. -/
theorem W_signature_factor {a s : ℕ} (ha : 0 < a) (hs : inertSignature a = s) :
    ∃ g : (SignatureLabels s → Circle₁) → ℝ, Measurable g ∧ W a =ᵐ[phaseLaw] g ∘ signaturePhases s := by
  subst s
  let m := signatureSpace (inertSignature a)
  have hm : m ≤ MeasurableSpace.pi := (signaturePhases_measurable (inertSignature a)).comap_le
  have lim : AEStronglyMeasurable[m] (centered a) phaseLaw := by
    apply (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := phaseLaw) hm).mem_of_tendsto
      (centered_tendsto ha)
    apply Eventually.of_forall
    intro H
    have mp : Measurable[m] (centeredPrefix a H) :=
      Finset.measurable_fun_sum _ fun i _ ↦ term_signature_measurable ha (Nat.succ_pos i)
    exact ⟨centeredPrefix a H,mp.stronglyMeasurable,prefix_ae a H⟩
  obtain ⟨g,hg,hg'⟩ := lim
  obtain ⟨h,hh,eq⟩ := hg.exists_eq_measurable_comp
  refine ⟨fun x ↦ mean a + h x,measurable_const.add hh.measurable,?_⟩
  rw [eq] at hg'
  filter_upwards [hg'] with u hu
  exact congrArg (mean a + ·) hu

/-- Theorem 3, mutual independence of signature subvectors. Each group contains
all the indicated readings at that signature. Absent signatures have empty fibers. -/
theorem signature_subvectors_independent {d : ℕ} (a : Fin d → ℕ) (ha : ∀ i, 0 < a i) :
    iIndepFun (fun (s : ℕ) (u : Phases) (i : {i : Fin d // inertSignature (a i) = s}) ↦
      W (a i.val) u) phaseLaw := by
  classical
  choose g mg hg using fun (s : ℕ) (i : {i : Fin d // inertSignature (a i) = s}) ↦
    W_signature_factor (ha i.val) i.property
  have hi := signaturePhases_independent.comp (fun s x i ↦ g s i x)
    (fun s ↦ Measurable.of_eval (mg s))
  apply hi.congr
  intro s
  filter_upwards [ae_all_iff.mpr (fun i ↦ (hg s i).symm)] with u hu
  funext i
  exact hu i

end CommonPrime
