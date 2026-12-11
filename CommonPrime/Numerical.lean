module

public import CommonPrime.GridBounds
public import CommonPrime.GridCertificate

@[expose] public section
noncomputable section
namespace CommonPrime
open Grid Finset MeasureTheory
open scoped Real

def zetaValue (s : ℝ) := ∑' i : ℕ, ((i+1:ℕ):ℝ)^(-s)
def betaValue := ∑' i : ℕ, (-1:ℝ)^i * βterm i
def splitProduct := ∏' i : ℕ, (1+splitExcess (i+1))

private theorem zeta_split (s : ℝ) (hs : 1 < s) (M : ℕ) :
    zetaValue s = zPrefix s M + ∑' i : ℕ, ((i+M+1:ℕ):ℝ)^(-s) :=
  ((Real.summable_nat_rpow.mpr (by linarith : -s < -1)).comp_injective
    Nat.succ_injective).sum_add_tsum_nat_add M |>.symm

theorem zeta32_box : 2.61237517191 ≤ zetaValue (3/2) ∧ zetaValue (3/2) ≤ 2.61237552547 := by
  have hp := z_grid 20000
  rw [totals_20000] at hp
  norm_num only [G,Nat.cast_ofNat,Nat.reducePow] at hp
  have ht := zeta_tail_box (d := -(3/2:ℝ)) (by norm_num) (M := 20000) (by decide)
  rw [show -(3/2:ℝ)+1 = -(1/2:ℝ) by norm_num] at ht
  simp only [Nat.reduceAdd,Nat.cast_ofNat,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 20001),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 20000),← Real.sqrt_eq_rpow] at ht
  have h₁ : 0.0141417820835 ≤ -(Real.sqrt 20001)⁻¹ / (-(1/2:ℝ)) := by
    have hu : Real.sqrt 20001 ≤ 141.4248917271 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    rw [show -(Real.sqrt 20001)⁻¹ / (-(1/2:ℝ)) = 2/Real.sqrt 20001 by ring,
      le_div_iff₀ (by positivity)]
    linarith
  have h₂ : -(Real.sqrt 20000)⁻¹ / (-(1/2:ℝ)) ≤ 0.014142135624 := by
    rw [show -(Real.sqrt 20000)⁻¹ / (-(1/2:ℝ)) = 2/Real.sqrt 20000 by ring,
      div_le_iff₀ (by positivity)]
    have hl : 141.421356237 ≤ Real.sqrt 20000 := by
      exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith
  rw [zeta_split (3/2) (by norm_num) 20000]
  constructor <;> linarith [hp.1,hp.2,ht.1,ht.2]

theorem zeta3_box : 1.20205690315 ≤ zetaValue 3 ∧ zetaValue 3 ≤ 1.20205690317 := by
  have hp := cube_grid 20000
  rw [totals_20000] at hp
  norm_num only [G,Nat.reducePow,Nat.cast_ofNat] at hp
  have ht := zeta_tail_box (d := -(3:ℝ)) (by norm_num) (M := 20000) (by decide)
  norm_num [show -(3:ℝ)+1 = -(2:ℝ) by norm_num,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 20001),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 20000)] at ht
  rw [zeta_split 3 (by norm_num) 20000]
  have hf (i : ℕ) : ((i+20000+1:ℕ):ℝ)^(-(3:ℝ)) = (((i:ℝ)+20000+1)^3)⁻¹ := by
    push_cast; rw [Real.rpow_neg (by positivity)]; norm_num
  simp_rw [hf]
  constructor <;> linarith [hp.1,hp.2,ht.1,ht.2]

theorem beta_box : 0.86450259095 ≤ betaValue ∧ betaValue ≤ 0.86450271597 := by
  have hp := beta_grid 20000
  rw [totals_20000] at hp
  norm_num only [G,Nat.reducePow,Nat.cast_ofNat] at hp
  have ha : Antitone βterm := fun i j h ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
    (by exact_mod_cast (show 2*i+1 ≤ 2*j+1 by omega)) (by norm_num)
  have hs : Summable βterm := (Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ) < -1)).comp_injective
    (show Function.Injective (fun i : ℕ ↦ 2*i+1) from fun i j h ↦ by dsimp at h; omega)
  have hb : Summable (fun i : ℕ ↦ (-1:ℝ)^i * βterm i) := hs.of_norm_bounded
    (fun i ↦ by simp [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ βterm i by unfold βterm; positivity)])
  have ht := beta_tail_box ha hb.hasSum.tendsto_sum_nat 10000
  change βprefix 20000 ≤ betaValue ∧ betaValue ≤ βprefix 20000 + βterm 20000 at ht
  have hbound : βterm 20000 ≤ 0.000000125 := by
    unfold βterm; norm_num only [Nat.reduceMul,Nat.reduceAdd,Nat.cast_ofNat]
    rw [Real.rpow_neg (by norm_num),← one_div,div_le_iff₀ (by positivity)]
    have hh : ((40001:ℝ)^(3/2:ℝ))^2 = (40001:ℝ)^3 := by
      rw [← Real.rpow_mul_natCast (by positivity)]; norm_num
    have hl : (8000000:ℝ) ≤ (40001:ℝ)^(3/2:ℝ) := by
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp; rw [hh]; norm_num
    linarith
  constructor <;> linarith [hp.1,hp.2,ht.1,ht.2]

theorem split_product_box : 1.07148512019 ≤ splitProduct ∧ splitProduct ≤ 1.07148513359 := by
  have hp := product_grid 20000
  rw [totals_20000] at hp
  norm_num only [G,Nat.reducePow,Nat.cast_ofNat] at hp
  have hm := omitted_product_box (M := 20000) (by decide)
  dsimp only at hm
  let f := fun i : ℕ ↦ 1+splitExcess (i+1)
  have hs : Summable (fun i : ℕ ↦ 10*((i+20000+1:ℕ):ℝ)^(-(3:ℝ))) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : -(3:ℝ) < -1)).comp_injective
      (show Function.Injective (fun i : ℕ ↦ i+20000+1) from fun i j h ↦ by dsimp at h; omega)).mul_left 10
  have hsum : Summable (fun i : ℕ ↦ ‖splitExcess (i+20000+1)‖) :=
    hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (split_bounds _).1]; exact (split_bounds _).2)
  have he : productPrefix 20000 * (∏' i, f (i+20000)) = splitProduct :=
    (multipliable_one_add_of_summable hsum).prod_mul_tprod_nat_mul' (f := f)
  rw [← he]
  change 1 ≤ (∏' i, f (i+20000)) ∧ (∏' i, f (i+20000)) ≤ (1-5/(20000:ℝ)^2)⁻¹ at hm
  constructor
  · calc
      _ ≤ productPrefix 20000 * 1 := by linarith [hp.1]
      _ ≤ _ := mul_le_mul_of_nonneg_left hm.1 (by linarith [hp.1])
  · calc
      _ ≤ (1.071485120191638:ℝ) * (1-5/(20000:ℝ)^2)⁻¹ := by
        apply mul_le_mul (by linarith [hp.2]) hm.2 (by linarith [hm.1]) (by norm_num)
      _ ≤ _ := by norm_num

theorem b_squared_box : 0.353553390593 ≤ b^2 ∧ b^2 ≤ 0.353553390594 := by
  have h : (b^2)^2 = (1/8:ℝ) := by
    unfold b; rw [← pow_mul,← Real.rpow_mul_natCast (by norm_num)]; norm_num
  constructor
  · apply (sq_le_sq₀ (by norm_num) (by positivity)).mp; rw [h]; norm_num
  · apply (sq_le_sq₀ (by positivity) (by norm_num)).mp; rw [h]; norm_num

/-- All numerical inputs, directed grid computations and infinite tails
are discharged. The two remaining hypotheses identify the disk energies. -/
theorem gain_of_euler
    (hS : S = 16*zetaValue (3/2)^2*betaValue^2/((1+b^2)*zetaValue 3))
    (hA : A = 16*zetaValue 3*splitProduct) :
    0.5129526 < (‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2 ∧
    (‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2 < 0.5129530 := by
  rw [gain_ratio]
  have x := b_squared_box
  have z := zeta32_box
  have q := zeta3_box
  have β := beta_box
  have p := split_product_box
  have hden : 0 < (1+b^2)*zetaValue 3 := mul_pos (by positivity) (by linarith [q.1])
  apply gain_box x
  · rw [hS]
    constructor
    · calc
        _ ≤ (16*2.61237517191^2*0.86450259095^2:ℝ)/((1+0.353553390594)*1.20205690317) := by norm_num
        _ ≤ _ := by gcongr <;> linarith
    · calc
        _ ≤ (16*2.61237552547^2*0.86450271597^2:ℝ)/((1+0.353553390593)*1.20205690315) := by gcongr <;> linarith
        _ ≤ _ := by norm_num
  · rw [hA]
    constructor
    · calc
        _ ≤ 16*(1.20205690315:ℝ)*1.07148512019 := by norm_num
        _ ≤ _ := by gcongr <;> linarith
    · calc
        _ ≤ 16*(1.20205690317:ℝ)*1.07148513359 := by gcongr <;> linarith
        _ ≤ _ := by norm_num

end CommonPrime
