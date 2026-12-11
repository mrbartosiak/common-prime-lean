module

public import CommonPrime.SpectralBounds
public import CommonPrime.BernsteinSmoothing

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset
open scoped unitInterval

def unitReading (B x : ℝ) := (1+x/B)/2

theorem unitReading_range {B x : ℝ} (hB : 0<B) (hx : |x| ≤ B) :
    0 ≤ unitReading B x ∧ unitReading B x ≤ 1 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h₁ : -1 ≤ x/B := (le_div_iff₀ hB).mpr (by linarith)
  have h₂ : x/B ≤ 1 := (div_le_one hB).mpr hu
  dsimp [unitReading]; constructor <;> linarith

theorem SpectralBound.abs_le {s : Finset ℕ} {hs : GoodLabels s} {V M : ℝ} {f : Phases → ℂ}
    (h : SpectralBound hs V M f) (ω : Phases) : ‖f ω‖ ≤ M := by
  obtain ⟨ι,S,v,b,_,hb,he⟩ := h
  rw [he ω]
  apply (norm_sum_le ..).trans
  simpa only [norm_mul,phaseCharacter,norm_prod,fourier_apply,Circle.norm_coe,prod_const_one,mul_one] using hb

theorem unitReading_spectral {s : Finset ℕ} {hs : GoodLabels s} {V B : ℝ} {x : Phases → ℝ}
    (hV : 0 ≤ V) (hB : 0 < B) (hx : SpectralBound hs V B (fun ω ↦ (x ω:ℂ))) :
    SpectralBound hs V 1 (fun ω ↦ (unitReading B (x ω):ℂ)) ∧
    SpectralBound hs V 1 (fun ω ↦ ((1-unitReading B (x ω):ℝ):ℂ)) := by
  have b : ‖((1/(2*B):ℝ):ℂ)‖*B = 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]; field_simp
  have half := (SpectralBound.constant (hs := hs) (1/2:ℂ)).mono hV le_rfl
  have hp := half.add (hx.scale ((1/(2*B):ℝ):ℂ))
  have hm := half.add (hx.scale (-((1/(2*B):ℝ):ℂ)))
  simp only [norm_neg,b,norm_div,norm_one,Complex.norm_ofNat] at hp hm
  constructor
  · convert hp using 1
    · norm_num
    · funext ω; dsimp [unitReading]; push_cast; ring
  · convert hm using 1
    · norm_num
    · funext ω; dsimp [unitReading]; push_cast; ring

/-- All characters produced by the scalar test have height at most nV, and
its absolute coefficient mass is bounded by the binomial sum 2^n. -/
theorem gridTest_spectral {s : Finset ℕ} {hs : GoodLabels s} {V : ℝ} {x : Phases → ℝ}
    (hV : 0 ≤ V) (hx : SpectralBound hs V 1 (fun ω ↦ (x ω:ℂ)))
    (hy : SpectralBound hs V 1 (fun ω ↦ ((1-x ω:ℝ):ℂ)))
    (n : ℕ) {g : ℝ → ℝ} (hg : ∀ t : I, |g t| ≤ 1) :
    SpectralBound hs (n*V) ((2:ℝ)^n) (fun ω ↦ ((gridTest n g (x ω):ℝ):ℂ)) := by
  let G (k : Fin (n+1)) (ω : Phases) : ℂ :=
    ((g ((k:ℝ)/n)*(n.choose k:ℝ):ℝ):ℂ)*((x ω:ℂ)^k.val*((1-x ω:ℝ):ℂ)^(n-k.val))
  have hG (k : Fin (n+1)) : SpectralBound hs (n*V) (n.choose k) (G k) := by
    have hh := ((hx.pow k.val).mul (hy.pow (n-k.val))).scale ((g ((k:ℝ)/n)*(n.choose k:ℝ):ℝ):ℂ)
    apply hh.mono
    · have h := k.is_le
      rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le h]
    · simp only [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n.choose k)),one_pow,mul_one]
      exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hg (bernstein.z k))
  have h := SpectralBound.sum univ G (fun k : Fin (n+1) ↦ (n.choose k:ℝ))
    (mul_nonneg (Nat.cast_nonneg n) hV) (fun k _ ↦ hG k)
  convert h using 1
  · have hh := Nat.sum_range_choose n
    rw [Finset.sum_range] at hh
    exact_mod_cast hh.symm
  · funext ω
    simp only [gridTest,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,G]
    apply sum_congr rfl; intro k _; ring

end CommonPrime
