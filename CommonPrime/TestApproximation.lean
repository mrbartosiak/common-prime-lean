module

public import CommonPrime.GridSpectral
public import CommonPrime.RectangleSandwich

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset
open scoped unitInterval

/-- A single finite polynomial approximates the soft rectangle test at
every phase, with the same bound at the prime phases and on Haar space. -/
theorem rectangle_polynomial {s : Finset ℕ} (hs : GoodLabels s) {d : ℕ}
    (R : Fin d → AxisInterval) (k : ℝ) {r B V : ℝ} (hr : 0<r) (hB : 0<B) (hV : 0 ≤ V)
    (H : ℕ) (hH : 0<H) (X : Fin d → Phases → ℝ)
    (hX : ∀ i, SpectralBound hs V B (fun ω ↦ (X i ω:ℂ))) :
    ∃ G : Phases → ℝ, SpectralBound hs (d*((H^4:ℕ)*V)) ((2:ℝ)^(d*H^4)) (fun ω ↦ (G ω:ℂ)) ∧
      ∀ ω, |G ω-rectangleRamp R k r (fun i ↦ X i ω)| ≤ d*(8*B/(r*(H:ℝ)^2)) := by
  let n := H^4
  let g (i : Fin d) (t : ℝ) := (R i).ramp k r (B*(2*t-1))
  let x (i : Fin d) (ω : Phases) := unitReading B (X i ω)
  let f (i : Fin d) (ω : Phases) := gridTest n (g i) (x i ω)
  have npos : 0<n := Nat.pow_pos hH
  have H0 : (0:ℝ)<H := by exact_mod_cast hH
  have xI (i : Fin d) (ω : Phases) : x i ω ∈ Set.Icc (0:ℝ) 1 :=
    unitReading_range hB (by simpa only [Complex.norm_real,Real.norm_eq_abs] using (hX i).abs_le ω)
  have gI (i : Fin d) (t : I) : 0 ≤ g i t ∧ g i t ≤ 1 := (R i).ramp_range .. 
  have hspec (i : Fin d) : SpectralBound hs (n*V) ((2:ℝ)^n) (fun ω ↦ (f i ω:ℂ)) := by
    obtain ⟨p,m⟩ := unitReading_spectral hV hB (hX i)
    exact gridTest_spectral hV p m n (fun t ↦ by rw [abs_of_nonneg (gI i t).1]; exact (gI i t).2)
  have spec := SpectralBound.prod univ (fun i ω ↦ (f i ω:ℂ)) _ _ (fun i _ ↦ hspec i)
  refine ⟨fun ω ↦ ∏ i, f i ω,?_,?_⟩
  · simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,prod_const,← pow_mul,
      Nat.mul_comm n d,Complex.ofReal_prod,n] using spec
  intro ω
  apply (abs_prod_sub_prod univ (fun i ↦ f i ω) (fun i ↦ (R i).ramp k r (X i ω))
    (fun _ ↦ 8*B/(r*(H:ℝ)^2)) ?_ ?_ ?_).trans_eq
  · simp
  · intro i _
    have fi := gridTest_bounds n (gI i) ⟨_,xI i ω⟩
    exact (abs_of_nonneg fi.1).le.trans fi.2
  · intro i _
    obtain ⟨lo,hi⟩ := (R i).ramp_range k r (X i ω)
    rwa [abs_of_nonneg lo]
  · intro i _
    let t : I := ⟨_,xI i ω⟩
    have inv : B*(2*(t:ℝ)-1) = X i ω := by dsimp [t,x,unitReading]; field_simp; ring
    have lip (v : I) : |g i v-g i t| ≤ (4*B/r)*|(v:ℝ)-t| := by
      apply ((R i).ramp_lip k hr ..).trans_eq
      rw [show B*(2*(v:ℝ)-1)-B*(2*(t:ℝ)-1) = (2*B)*((v:ℝ)-t) by ring,abs_mul,abs_of_pos (by positivity : 0<2*B)]
      ring
    have approx := gridTest_error npos t (by positivity : 0≤4*B/r)
      (by positivity : 0<(1:ℝ)/(H:ℝ)^2) lip
    change |f i ω-(R i).ramp k r (B*(2*(t:ℝ)-1))| ≤ _ at approx
    rw [inv] at approx
    apply approx.trans_eq
    dsimp [n]; push_cast; field_simp; ring

end CommonPrime
