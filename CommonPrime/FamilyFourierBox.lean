module

public import CommonPrime.FamilyLabels
public import CommonPrime.CutoffSizes
public import CommonPrime.BoxPrime

@[expose] public section
noncomputable section
namespace CommonPrime
open Real PrimeSum Finset Filter
open scoped Topology

def familyModeHeight {d : ℕ} (a : Fin d → ℕ) (H : ℕ) : ℝ := 1+(univ.sup a:ℕ)*(H:ℝ)
def familyBoxRadius {d : ℕ} (a : Fin d → ℕ) (H : ℕ) : ℝ :=
  (d+1:ℝ)*(H:ℝ)^4*familyModeHeight a H

theorem family_height_room {d : ℕ} (a : Fin d → ℕ) :
    ∀ᶠ Z : ℕ in atTop, let H := lawNormCutoff d Z
      ((d:ℝ)*(H:ℝ)^4*familyModeHeight a H ≤ lawHeight Z) ∧
      ∀ v : familyLabels a H → ℤ, (∀ c, |(v c:ℝ)| ≤ familyBoxRadius a H) →
        radicalHeight v ≤ lawHeight Z := by
  let A : ℝ := (univ.sup a:ℕ)
  let C := ((d:ℝ)+1)^2*(A+1)^2
  have A0 : 0 ≤ A := Nat.cast_nonneg _
  have d0 := Nat.cast_nonneg (α := ℝ) d
  have C1 : 1 ≤ C := mul_le_mul (one_le_pow₀ (by linarith : 1 ≤ (d:ℝ)+1))
      (one_le_pow₀ (by linarith : 1 ≤ A+1)) (by norm_num : (0:ℝ) ≤ 1) (by positivity) |>.trans' (by norm_num)
  filter_upwards [lawHeight_polynomial C C1 7,loglogSize_atTop.eventually_ge_atTop 1,
    (lawNormCutoff_atTop d).eventually_ge_atTop 1] with Z h ht hH
  let H := lawNormCutoff d Z
  let t := loglogSize Z
  have t1 : 1 ≤ t := ht
  have t0 : 0 ≤ t := by linarith
  have H1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have H0 := Nat.cast_nonneg (α := ℝ) H
  have Ht : (H:ℝ) ≤ t := lawNormCutoff_le_size d Z t0
  have V0 : 0 ≤ familyModeHeight a H := by dsimp [familyModeHeight]; positivity
  have Hlb : 1 ≤ ((d:ℝ)+1)*t := by nlinarith only [t1,mul_nonneg d0 t0]
  have Vt : familyModeHeight a H ≤ (A+1)*t := by
    change 1 + A*H ≤ _
    linarith only [mul_le_mul_of_nonneg_left Ht A0,t1]
  have H4 := pow_le_pow_left₀ H0 Ht 4
  have box : familyBoxRadius a H ≤ ((d:ℝ)+1)*t^4*((A+1)*t) := by
    dsimp [familyBoxRadius]; gcongr
  have Vt1 : 1 ≤ (A+1)*t := by nlinarith only [t1,mul_nonneg t0 A0]
  have total : (((d:ℝ)+1)*t)*(((d:ℝ)+1)*t^4*((A+1)*t))*((A+1)*t) ≤ lawHeight Z := by
    apply le_trans _ h; apply le_of_eq; dsimp [C,t]; ring
  constructor
  · have hh : (d:ℝ)*H^4*familyModeHeight a H ≤ familyBoxRadius a H := by
      unfold familyBoxRadius; gcongr; linarith
    apply hh.trans (box.trans ?_)
    apply le_trans _ total
    have nonneg : 0 ≤ ((d:ℝ)+1)*t^4*((A+1)*t) := by positivity
    exact (le_mul_of_one_le_left nonneg Hlb).trans
      (le_mul_of_one_le_right (by positivity) Vt1)
  · intro v hv
    have n : ((familyLabels a H).card:ℝ) ≤ ((d:ℝ)+1)*t := by
      have hh : ((familyLabels a H).card:ℝ) ≤ d*(H:ℝ) := by exact_mod_cast familyLabels_card a H
      nlinarith only [hh,mul_le_mul_of_nonneg_left Ht d0,t0]
    have csmall (c : familyLabels a H) : Real.sqrt c.val ≤ (A+1)*t := by
      have hc : (c.val:ℝ) ≤ A*H := by dsimp only [A]; exact_mod_cast familyLabels_size a H c.2
      apply le_trans _ Vt
      change _ ≤ 1+A*H
      nlinarith only [hc,Real.sq_sqrt (Nat.cast_nonneg c.val),sq_nonneg (Real.sqrt c.val-1)]
    calc
      _ ≤ ∑ _c : familyLabels a H, (((d:ℝ)+1)*t^4*((A+1)*t))*((A+1)*t) := by
        apply sum_le_sum; intro c _
        exact mul_le_mul ((hv c).trans box) (csmall c) (Real.sqrt_nonneg _) (by positivity)
      _ ≤ _ := by
        rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,← mul_assoc]
        apply le_trans _ total; gcongr

theorem coefficient_le_radicalHeight {s : Finset ℕ} (hs : GoodLabels s) (v : s → ℤ) (c : s) :
    |(v c:ℝ)| ≤ radicalHeight v := by
  have hc : (1:ℝ) ≤ c.val := by exact_mod_cast (hs c c.2).1.le
  have hroot : 1 ≤ Real.sqrt c.val :=
    (Real.le_sqrt (by norm_num : (0:ℝ) ≤ 1) (Nat.cast_nonneg _)).mpr (by simpa using hc)
  apply (le_mul_of_one_le_right (abs_nonneg _) hroot).trans
  unfold radicalHeight
  exact single_le_sum (fun j (_ : j ∈ (univ : Finset s)) ↦ mul_nonneg (abs_nonneg (v j:ℝ)) (Real.sqrt_nonneg j.val)) (mem_univ c)

/-- Uniform over every nonzero vector in the growing box of the actual
family, including modes involving all coordinates at once. -/
theorem full_family_prime_box {d : ℕ} (a : Fin d → ℕ) : ∀ᶠ Z : ℕ in atTop,
    let H := lawNormCutoff d Z
    ∀ v : familyLabels a H → ℤ, (∃ i, v i ≠ 0) →
      (∀ c, |(v c:ℝ)| ≤ familyBoxRadius a H) →
      ‖(∑ p ∈ dyadicPrimes3 Z, osc (p*radicalFrequency v))/((dyadicPrimes3 Z).card:ℂ)‖ ≤
        (360*(Real.log 2)⁻¹)/(lawHeight Z:ℝ)^9 := by
  filter_upwards [box_dyadic_prime,lawHeight_field d,lawHeight_logs,family_height_room a] with Z hc hD hl hR
  dsimp only
  intro v hv hbox
  exact hc _ (familyLabels_good a _) v hv _ hl.1 (hR.2 v hbox) hl.2.1 hl.2.2 (hD _ (familyLabels_card a _))

end CommonPrime
