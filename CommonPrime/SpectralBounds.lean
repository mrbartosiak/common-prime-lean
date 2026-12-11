module

public import CommonPrime.FiniteCharacters

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset

/-- A finite expansion into actual Haar characters with weighted frequency
height at most V and total absolute coefficient mass at most M. Repeated
frequencies are permitted. -/
def SpectralBound {s : Finset ℕ} (hs : GoodLabels s) (V M : ℝ) (f : Phases → ℂ) : Prop :=
  ∃ (I : Type) (S : Finset I) (v : I → s → ℤ) (b : I → ℂ),
    (∀ i ∈ S, radicalHeight (v i) ≤ V) ∧ (∑ i ∈ S, ‖b i‖) ≤ M ∧
    ∀ ω, f ω = ∑ i ∈ S, b i*phaseCharacter hs (v i) ω

namespace SpectralBound
variable {s : Finset ℕ} {hs : GoodLabels s} {V W M L : ℝ} {f g : Phases → ℂ}

theorem mono (hf : SpectralBound hs V M f) {V' M' : ℝ} (hV : V ≤ V') (hM : M ≤ M') :
    SpectralBound hs V' M' f := by
  obtain ⟨I,S,v,b,hv,hb,he⟩ := hf
  exact ⟨I,S,v,b,fun i hi ↦ (hv i hi).trans hV,hb.trans hM,he⟩

theorem character (v : s → ℤ) (b : ℂ) :
    SpectralBound hs (radicalHeight v) ‖b‖ (fun ω ↦ b*phaseCharacter hs v ω) := by
  exact ⟨Unit,univ,fun _ ↦ v,fun _ ↦ b,by simp,by simp,by simp⟩

theorem constant (b : ℂ) : SpectralBound hs 0 ‖b‖ (fun _ ↦ b) := by
  simpa only [radicalHeight,Pi.zero_apply,Int.cast_zero,abs_zero,zero_mul,sum_const_zero,
    phaseCharacter_zero,mul_one] using character (hs := hs) 0 b

theorem add (hf : SpectralBound hs V M f) (hg : SpectralBound hs V L g) :
    SpectralBound hs V (M+L) (fun ω ↦ f ω+g ω) := by
  classical
  obtain ⟨I,S,v,b,hv,hb,he⟩ := hf
  obtain ⟨J,T,w,c,hw,hc,hg⟩ := hg
  refine ⟨I ⊕ J,S.disjSum T,Sum.elim v w,Sum.elim b c,?_,?_,?_⟩
  · intro i hi; cases i with
    | inl i => exact hv _ (by simpa using hi)
    | inr j => exact hw _ (by simpa using hi)
  · simpa only [sum_disjSum,Sum.elim_inl,Sum.elim_inr] using add_le_add hb hc
  · intro ω; simp [sum_disjSum,he ω,hg ω]

theorem scale (hf : SpectralBound hs V M f) (c : ℂ) :
    SpectralBound hs V (‖c‖*M) (fun ω ↦ c*f ω) := by
  obtain ⟨I,S,v,b,hv,hb,he⟩ := hf
  refine ⟨I,S,v,fun i ↦ c*b i,hv,?_,?_⟩
  · simpa only [norm_mul,← mul_sum] using mul_le_mul_of_nonneg_left hb (norm_nonneg c)
  · intro ω; simp only [he ω,mul_sum,mul_assoc]

theorem mul (hf : SpectralBound hs V M f) (hg : SpectralBound hs W L g) :
    SpectralBound hs (V+W) (M*L) (fun ω ↦ f ω*g ω) := by
  classical
  obtain ⟨I,S,v,b,hv,hb,he⟩ := hf
  obtain ⟨J,T,w,c,hw,hc,hg⟩ := hg
  refine ⟨I × J,S ×ˢ T,fun z ↦ v z.1+w z.2,fun z ↦ b z.1*c z.2,?_,?_,?_⟩
  · intro z hz
    exact (radicalHeight_add ..).trans (add_le_add (hv _ (mem_product.mp hz).1) (hw _ (mem_product.mp hz).2))
  · simp only [sum_product,norm_mul,← mul_sum,← sum_mul]
    exact mul_le_mul hb hc (sum_nonneg fun _ _ ↦ norm_nonneg _) ((sum_nonneg fun _ _ ↦ norm_nonneg _).trans hb)
  · intro ω
    change f ω*g ω = _
    rw [he ω,hg ω,sum_product,sum_mul]
    apply sum_congr rfl; intro i _
    rw [mul_sum]
    apply sum_congr rfl; intro j _
    rw [phaseCharacter_add]; ring

theorem pow (hf : SpectralBound hs V M f) (n : ℕ) :
    SpectralBound hs (n*V) (M^n) (fun ω ↦ f ω^n) := by
  induction n with
  | zero => simpa using constant (hs := hs) 1
  | succ n ih => simpa [pow_succ,add_mul] using ih.mul hf

theorem sum {J : Type} (S : Finset J) (G : J → Phases → ℂ) (A : J → ℝ)
    (hV : 0 ≤ V) (hG : ∀ j ∈ S, SpectralBound hs V (A j) (G j)) :
    SpectralBound hs V (∑ j ∈ S, A j) (fun ω ↦ ∑ j ∈ S, G j ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (constant (hs := hs) 0).mono hV le_rfl
  | @insert j S hj ih =>
    simpa [hj] using (hG j (mem_insert_self ..)).add (ih (fun k hk ↦ hG _ (mem_insert_of_mem hk)))

theorem prod {J : Type} (S : Finset J) (G : J → Phases → ℂ) (A B : J → ℝ)
    (hG : ∀ j ∈ S, SpectralBound hs (A j) (B j) (G j)) :
    SpectralBound hs (∑ j ∈ S, A j) (∏ j ∈ S, B j) (fun ω ↦ ∏ j ∈ S, G j ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using constant (hs := hs) 1
  | @insert j S hj ih =>
    simpa [hj] using (hG j (mem_insert_self ..)).mul (ih (fun k hk ↦ hG _ (mem_insert_of_mem hk)))

/-- Transfer a finite polynomial uniformly by its coefficient mass, after
checking every nonconstant character up to the stated height. -/
theorem transfer (hf : SpectralBound hs V M f) (P : Finset ℕ) (hP : P.Nonempty)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hchar : ∀ v : s → ℤ, (∃ i, v i ≠ 0) → radicalHeight v ≤ V →
      ‖(∑ p ∈ P, osc (p*radicalFrequency v))/(P.card:ℂ)‖ ≤ δ) :
    ‖(∑ p ∈ P, f (primePhases p))/(P.card:ℂ) - ∫ ω, f ω ∂phaseLaw‖ ≤ M*δ := by
  classical
  obtain ⟨I,S,v,b,hv,hb,he⟩ := hf
  have intg i : Integrable (fun ω ↦ b i*phaseCharacter hs (v i) ω) phaseLaw :=
    (continuous_const.mul (phaseCharacter_continuous hs _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [he]
  rw [integral_finsetSum S (fun i _ ↦ intg i),sum_comm,sum_div,← sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i ∈ S, ‖b i‖*δ := by
      apply sum_le_sum; intro i hi
      rw [← mul_sum,integral_const_mul,mul_div_assoc,← mul_sub,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      by_cases h : ∃ c, v i c ≠ 0
      · rw [phaseCharacter_haar hs h,sub_zero]
        simpa only [phaseCharacter_prime] using hchar (v i) h (hv i hi)
      · push Not at h
        have h0 : v i = 0 := funext h
        have hp : (P.card:ℂ) ≠ 0 := by exact_mod_cast hP.card_pos.ne'
        simp [h0,phaseCharacter_zero,hp,hδ]
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hb hδ

end SpectralBound
end CommonPrime
