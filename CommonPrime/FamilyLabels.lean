module

public import CommonPrime.SpectralBounds
public import CommonPrime.QuantitativeTails

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset

def familyLabels {d : ℕ} (a : Fin d → ℕ) (H : ℕ) : Finset ℕ :=
  univ.biUnion fun i : Fin d ↦ (Ioc 0 H).biUnion fun n ↦
    if 1 < radical (a i*n) ∧ weight n ≠ 0 then {radical (a i*n)} else ∅

theorem mem_familyLabels {d c H : ℕ} {a : Fin d → ℕ} :
    c ∈ familyLabels a H ↔ ∃ i n, n ∈ Ioc 0 H ∧ 1 < radical (a i*n) ∧ weight n ≠ 0 ∧ c = radical (a i*n) := by
  classical
  unfold familyLabels
  simp only [mem_biUnion,mem_univ,true_and]
  constructor
  · rintro ⟨i,n,hn,h⟩
    split_ifs at h with hc
    · exact ⟨i,n,hn,hc.1,hc.2,mem_singleton.mp h⟩
    · simp at h
  · rintro ⟨i,n,hn,h,hw,rfl⟩
    exact ⟨i,n,hn,by simp [h,hw]⟩

theorem familyLabels_good {d : ℕ} (a : Fin d → ℕ) (H : ℕ) : GoodLabels (familyLabels a H) := by
  intro c hc
  obtain ⟨i,n,_,hr,_,rfl⟩ := mem_familyLabels.mp hc
  exact ⟨hr,(parts_spec _).2.1⟩

theorem familyLabels_card {d : ℕ} (a : Fin d → ℕ) (H : ℕ) : (familyLabels a H).card ≤ d*H := by
  classical
  unfold familyLabels
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i : Fin d, ∑ _n ∈ Ioc 0 H, 1 := by
      apply sum_le_sum; intro i _
      apply card_biUnion_le.trans (sum_le_sum (fun n _ ↦ ?_))
      split_ifs <;> simp
    _ = _ := by simp

theorem familyLabels_size {d : ℕ} (a : Fin d → ℕ) (H : ℕ) {c : ℕ} (hc : c ∈ familyLabels a H) :
    c ≤ (univ.sup a)*H := by
  obtain ⟨i,n,hn,h,_,rfl⟩ := mem_familyLabels.mp hc
  have he := (parts_spec (a i*n)).1
  have hp : a i*n ≠ 0 := by
    intro hz; rw [hz] at h
    have := (parts_spec 0).2.2.mpr (by exact ⟨0,rfl⟩)
    omega
  have hk : 0 < harmonic (a i*n) := by
    by_contra! hzero
    apply hp; rw [← he,Nat.eq_zero_of_le_zero hzero]; simp
  calc
    _ ≤ harmonic (a i*n)^2 * radical (a i*n) := Nat.le_mul_of_pos_left _ (Nat.pow_pos hk)
    _ = _ := he
    _ ≤ _ := Nat.mul_le_mul (Finset.le_sup (mem_univ i)) (mem_Ioc.mp hn).2

private def coordMode {s : Finset ℕ} (c : s) (k : ℤ) (j : s) := if j=c then k else 0

private theorem coordCharacter {s : Finset ℕ} (hs : GoodLabels s) (c : s) (k : ℤ) (ω : Phases) :
    phaseCharacter hs (coordMode c k) ω = fourier k (ω ⟨c.val,hs c c.2⟩) := by
  classical
  unfold phaseCharacter
  rw [prod_eq_single c]
  · simp [coordMode]
  · intro j _ hj; simp [coordMode,hj]
  · simp

private theorem coordHeight {s : Finset ℕ} (c : s) (k : ℤ) :
    radicalHeight (coordMode c k) = |(k:ℝ)| *Real.sqrt c.val := by
  classical
  unfold radicalHeight
  rw [sum_eq_single c]
  · simp [coordMode]
  · intro j _ hj; simp [coordMode,hj]
  · simp

theorem wave_spectral {s : Finset ℕ} (hs : GoodLabels s) (c : s) (k : ℕ) :
    SpectralBound hs (k*Real.sqrt c.val) 1 (fun ω ↦ ((wave k (ω ⟨c.val,hs c c.2⟩):ℝ):ℂ)) := by
  let z := Complex.exp (-(3*Real.pi/4:ℝ)*Complex.I)
  have hz : ‖z‖ = 1 := by simpa [z] using Complex.norm_exp_ofReal_mul_I (-(3*Real.pi/4:ℝ))
  let b := z/2
  have hb : ‖b‖ = 1/2 := by simp [b,hz]
  have pos := SpectralBound.character (hs := hs) (coordMode c (k:ℤ)) b
  have neg := SpectralBound.character (hs := hs) (coordMode c (-(k:ℤ))) (star b)
  simp only [coordHeight,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k),hb,Int.cast_neg,abs_neg,norm_star] at pos neg
  have sum := pos.add neg
  convert sum using 1
  · norm_num
  · funext ω
    simp only [coordCharacter,wave,Complex.re_eq_add_conj,fourier_neg,map_mul]
    change _ = z/2 * _ + (starRingEnd ℂ) (z/2) * _
    rw [map_div₀]; norm_num only [map_ofNat]; dsimp [z]; ring

/-- The height is bounded directly by the original frequency √(an).
The coefficient mass bound covers the coherent contribution as well. -/
theorem fullValue_spectral {d : ℕ} (a : Fin d → ℕ) (H : ℕ) (i : Fin d)
    {C : ℝ} (hC : 0 ≤ C) (hweight : ∀ n : ℕ, 0 < n → weight n ≤ C) :
    SpectralBound (familyLabels_good a H) (1+(univ.sup a)*H) (2*C*H)
      (fun ω ↦ ((fullValue (a i) H ω:ℝ):ℂ)) := by
  classical
  let hs := familyLabels_good a H
  let V : ℝ := 1+(univ.sup a)*H
  have V0 : 0 ≤ V := by dsimp [V]; positivity
  have single (j : Fin H) :
      SpectralBound hs V (2*C) (fun ω ↦ ((squareTerm (a i) (j+1)+term (a i) (j+1) ω:ℝ):ℂ)) := by
    let n : ℕ := j+1
    let m := a i*n
    have hn : n ∈ Ioc 0 H := mem_Ioc.mpr ⟨Nat.succ_pos _,j.isLt⟩
    have hw := hweight n (mem_Ioc.mp hn).1
    have ws : |squareTerm (a i) n| ≤ C := by
      by_cases iss : IsSquare m
      · change IsSquare (a i*n) at iss
        rw [squareTerm,Set.indicator_of_mem (show n ∈ {m : ℕ | IsSquare (a i*m)} from iss),abs_mul,abs_of_nonneg (weight_nonneg n)]
        exact (mul_le_of_le_one_right (weight_nonneg n) (Real.abs_cos_le_one _)).trans hw
      · change ¬ IsSquare (a i*n) at iss
        rw [squareTerm,Set.indicator_of_notMem (show n ∉ {m : ℕ | IsSquare (a i*m)} from iss)]
        simpa using hC
    have sc := (SpectralBound.constant (hs := hs) ((squareTerm (a i) n:ℝ):ℂ)).mono V0 (by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using ws)
    have tr : SpectralBound hs V C (fun ω ↦ ((term (a i) n ω:ℝ):ℂ)) := by
      by_cases h : 1 < radical m ∧ weight n ≠ 0
      · let c : familyLabels a H := ⟨radical m,mem_familyLabels.mpr ⟨i,n,hn,h.1,h.2,rfl⟩⟩
        have hsq := (parts_spec m).1
        have he : (harmonic m:ℝ)^2*radical m = m := by exact_mod_cast hsq
        have hroot : harmonic m*Real.sqrt c.val = Real.sqrt m := by
          apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
          rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt (Nat.cast_nonneg _)]
          exact he
        have hv : harmonic m*Real.sqrt c.val ≤ V := by
          rw [hroot]
          have hm : (m:ℝ) ≤ (univ.sup a:ℕ)*(H:ℝ) := by
            exact_mod_cast Nat.mul_le_mul (Finset.le_sup (mem_univ i)) (mem_Ioc.mp hn).2
          dsimp [V]
          nlinarith only [Real.sq_sqrt (Nat.cast_nonneg m),hm,sq_nonneg (Real.sqrt m-1)]
        have hh := ((wave_spectral hs c (harmonic m)).scale (weight n:ℂ)).mono hv (by
          simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg n),mul_one] using hw)
        simpa only [term,centeredWave,Complex.ofReal_mul,c,label,m,h.1,dite_eq_left] using hh
      · have ht (ω : Phases) : term (a i) n ω = 0 := by
          by_cases hr : 1 < radical m
          · have hw0 : weight n = 0 := by by_contra hne; exact h ⟨hr,hne⟩
            simp [term,hw0]
          · simp [term,centeredWave,show ¬1<radical (a i*n) from hr]
        simpa only [ht,Complex.ofReal_zero] using (SpectralBound.constant (hs := hs) 0).mono V0 (by simpa using hC)
    simpa only [Complex.ofReal_add,← two_mul] using sc.add tr
  have hh := SpectralBound.sum (hs := hs) (univ : Finset (Fin H)) _ _ V0 (fun j _ ↦ single j)
  convert hh using 1
  · simp; ring
  · funext ω
    simp [fullValue,centeredPrefix,meanPrefix,Finset.sum_range,sum_add_distrib]

end CommonPrime
