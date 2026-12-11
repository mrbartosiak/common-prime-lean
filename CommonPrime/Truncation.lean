module

public import CommonPrime.Boundary

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory
open scoped Real

/-- Popov's closed-count truncation restricted to integral squared radii a*p².
The quantifiers retain uniformity in the cutoff and in the two integer inputs. -/
def PopovInput : Prop := ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧
  ∀ a p J : ℕ, 3 ≤ a*p^2 → 3 ≤ J →
    let x := (a*p^2:ℕ)
    |(closedCount x:ℝ) - π*x - (x:ℝ)^(1/4:ℝ)*diskPrefix a J p| ≤
      C*((x:ℝ)^(1/2+δ)*(J:ℝ)^(-(1/2:ℝ))+(J:ℝ)^δ)

theorem normalization (a p : ℕ) :
    Real.sqrt ((p:ℝ)*Real.sqrt a) = ((a*p^2:ℕ):ℝ)^(1/4:ℝ) := by
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul (Nat.cast_nonneg a), Real.mul_rpow (Nat.cast_nonneg a) (sq_nonneg _),
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p)]
  norm_num; ring

theorem normalized_closed_jump (a p : ℕ) (hp : p.Prime) (hr : p%4 = 3) :
    ((closedCount (a*p^2):ℝ) - ∑ n ∈ Finset.range (a*p^2), (r₂ n:ℝ))/Real.sqrt (p*Real.sqrt a) =
      (r₂ a:ℝ)*((a*p^2:ℕ):ℝ)^(-(1/4:ℝ)) := by
  rw [closedCount_shells,Finset.sum_range_succ,Nat.cast_add,Nat.cast_sum,inert_jump a p hp hr,
    add_sub_cancel_left,normalization,Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv]

/-- At every sample p≥3, the actual moving radial cutoff and its lower bound. -/
theorem cutoff_bounds {p : ℕ} (hp : 3 ≤ p) :
    2 ≤ movingCutoff p ∧ (p:ℝ)^(3/4:ℝ)/2 ≤ movingCutoff p ∧ (movingCutoff p:ℝ) ≤ (p:ℝ)^(3/4:ℝ) := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hx : (2:ℝ) ≤ (p:ℝ)^(3/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (4:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
    calc
      (16:ℝ) ≤ 3^3 := by norm_num
      _ ≤ _ := by gcongr
  have hh : 2 ≤ movingCutoff p := Nat.le_floor hx
  have hfloor := Nat.lt_floor_add_one ((p:ℝ)^(3/4:ℝ))
  have hl : (2:ℝ) ≤ movingCutoff p := by exact_mod_cast hh
  change _ < (movingCutoff p:ℝ)+1 at hfloor
  exact ⟨hh,by linarith,Nat.floor_le (by positivity)⟩

/-- Manuscript (pointtail), conditional only on the indicated Popov estimate. -/
theorem pointtail_of_popov (h : PopovInput) {a : ℕ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p : ℕ, 3 ≤ p →
      |diskError a p - diskPrefix a (movingCutoff p^2) p| ≤
        B*((p:ℝ)^(-(3/16:ℝ))+(p:ℝ)^(-(29/64:ℝ))) := by
  obtain ⟨C,hC,hc⟩ := h (1/32) (by norm_num)
  let c := (a:ℝ)^(9/32:ℝ)
  let d := (a:ℝ)^(-(1/4:ℝ))
  refine ⟨C*(2*c+d),by dsimp [c,d]; positivity,?_⟩
  intro p hp
  let k := movingCutoff p
  let x := a*p^2
  obtain ⟨hk,hl,hu⟩ := cutoff_bounds hp
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hx' : (0:ℝ) < x := by dsimp [x]; positivity
  have hx₃ : 3 ≤ x := by dsimp [x]; nlinarith [Nat.mul_le_mul_right (p^2) ha]
  have hJ : 3 ≤ k^2 := by nlinarith only [hk]
  have hb := hc a p (k^2) hx₃ hJ
  change |(closedCount x:ℝ)-π*x-(x:ℝ)^(1/4:ℝ)*diskPrefix a (k^2) p| ≤ _ at hb
  have hnorm : diskError a p - diskPrefix a (k^2) p =
      ((closedCount x:ℝ)-π*x-(x:ℝ)^(1/4:ℝ)*diskPrefix a (k^2) p)/(x:ℝ)^(1/4:ℝ) := by
    unfold diskError; rw [normalization]; dsimp [x]; push_cast; field_simp
  have hscale (e : ℝ) : (x:ℝ)^e = (a:ℝ)^e*(p:ℝ)^(2*e) := by
    dsimp [x]; push_cast
    rw [Real.mul_rpow ha'.le (sq_nonneg _),← Real.rpow_natCast_mul hp'.le]; norm_num
  have hkpow (e : ℝ) : ((k^2:ℕ):ℝ)^e = (k:ℝ)^(2*e) := by
    push_cast; rw [← Real.rpow_natCast_mul hk'.le]; norm_num
  have hinv : (k:ℝ)⁻¹ ≤ 2*(p:ℝ)^(-(3/4:ℝ)) := by
    rw [Real.rpow_neg hp'.le,← one_div,← div_eq_mul_inv,div_le_div_iff₀ hk' (by positivity)]
    change (p:ℝ)^(3/4:ℝ)/2 ≤ (k:ℝ) at hl; linarith
  have hsmall : (k:ℝ)^(1/16:ℝ) ≤ (p:ℝ)^(3/64:ℝ) := by
    have hh := Real.rpow_le_rpow hk'.le hu (by norm_num : (0:ℝ) ≤ 1/16)
    rwa [← Real.rpow_mul hp'.le,show (3/4:ℝ)*(1/16) = 3/64 by norm_num] at hh
  rw [hnorm,abs_div,abs_of_pos (Real.rpow_pos_of_pos hx' _)]
  apply (div_le_div_of_nonneg_right hb (by positivity)).trans
  change C*((x:ℝ)^(1/2+1/32:ℝ)*((k^2:ℕ):ℝ)^(-(1/2:ℝ))+((k^2:ℕ):ℝ)^(1/32:ℝ))/(x:ℝ)^(1/4:ℝ) ≤ _
  rw [div_eq_mul_inv,← Real.rpow_neg hx'.le,hkpow,hkpow]
  norm_num only [show (2:ℝ)*(-(1/2)) = -1 by norm_num,Real.rpow_neg_one,
    show (2:ℝ)*(1/32) = 1/16 by norm_num]
  calc
    _ = C*((x:ℝ)^(9/32:ℝ)*(k:ℝ)⁻¹+(k:ℝ)^(1/16:ℝ)*(x:ℝ)^(-(1/4:ℝ))) := by
      have hh : (x:ℝ)^(9/32:ℝ) = (x:ℝ)^(1/2+1/32:ℝ)*(x:ℝ)^(-(1/4:ℝ)) := by
        rw [← Real.rpow_add hx']; norm_num
      rw [hh]; ring_nf
    _ ≤ C*((x:ℝ)^(9/32:ℝ)*(2*(p:ℝ)^(-(3/4:ℝ)))+(p:ℝ)^(3/64:ℝ)*(x:ℝ)^(-(1/4:ℝ))) := by gcongr
    _ = C*(2*c*(p:ℝ)^(-(3/16:ℝ))+d*(p:ℝ)^(-(29/64:ℝ))) := by
      rw [hscale,hscale]; dsimp [c,d]
      rw [show -(3/16:ℝ) = 2*(9/32)+(-(3/4)) by norm_num,Real.rpow_add hp',
        show -(29/64:ℝ) = 3/64+2*(-(1/4)) by norm_num,Real.rpow_add hp']; ring
    _ ≤ _ := by
      have hc' : 0 ≤ c := by dsimp [c]; positivity
      have hd' : 0 ≤ d := by dsimp [d]; positivity
      rw [mul_assoc C]; apply mul_le_mul_of_nonneg_left _ hC
      nlinarith only [mul_nonneg hd' (Real.rpow_nonneg hp'.le (-(3/16:ℝ))),
        mul_nonneg hc' (Real.rpow_nonneg hp'.le (-(29/64:ℝ)))]

end CommonPrime
