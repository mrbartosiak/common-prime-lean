module

public import CommonPrime.RadicalField
public import Mathlib.NumberTheory.NumberField.House

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset NumberField

instance radicalField_numberField (s : Finset ℕ) : NumberField (radicalField s) where

private theorem fieldRoot_integral (s : Finset ℕ) (c : s) : IsIntegral ℤ (fieldRoot s c) := by
  apply IsIntegral.of_pow (by decide : 0 < 2)
  rw [fieldRoot_sq]
  exact isIntegral_natCast _

private theorem house_root (s : Finset ℕ) (c : s) :
    house (fieldRoot s c) = Real.sqrt c.val := by
  have hc : house ((c.val : ℕ) : radicalField s) = (c.val:ℝ) := by
    simpa using (house_intCast (K := radicalField s) (c.val:ℤ))
  have h := (house_pow (fieldRoot s c) 2).symm
  rw [fieldRoot_sq,hc] at h
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) c.val),
    house_nonneg (fieldRoot s c),Real.sqrt_nonneg (c.val:ℝ)]

def integerRadicalForm (s : Finset ℕ) (v : s → ℤ) (z : ℤ) : radicalField s :=
  (z : radicalField s) + ∑ c : s, (v c : radicalField s)*fieldRoot s c

theorem integerRadicalForm_ne_zero (s : Finset ℕ) (hs : ∀ c ∈ s, 1 < c ∧ Squarefree c)
    (v : s → ℤ) (hv : ∃ c, v c ≠ 0) (z : ℤ) : integerRadicalForm s v z ≠ 0 := by
  classical
  obtain ⟨c,hc⟩ := hv
  have ns : ¬ IsSquare c.val := by
    simpa using squarefree_mul_nonsquare (hs c c.property).2 squarefree_one
      (show c.val ≠ 1 by have := (hs c c.property).1; omega)
  have tr := trace_nonsquare_root ns (fieldRoot_sq s c)
  intro hz
  have eq := congrArg (fun x : radicalField s ↦ Algebra.trace ℚ (radicalField s) (x*fieldRoot s c)) hz
  simp only [integerRadicalForm,add_mul,sum_mul,← zsmul_eq_mul,smul_mul_assoc,map_add,map_sum,map_zsmul,
    tr,zsmul_zero,zero_add,zero_mul,map_zero] at eq
  simp_rw [fun d : s ↦ trace_root_pair d c (hs d d.property).2 (hs c c.property).2] at eq
  simp [zsmul_eq_mul] at eq
  have hD : (Module.finrank ℚ (radicalField s):ℚ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hn : (c.val:ℚ) ≠ 0 := by exact_mod_cast (hs c c.property).2.ne_zero
  aesop

private theorem integerRadicalForm_integral (s : Finset ℕ) (v : s → ℤ) (z : ℤ) :
    IsIntegral ℤ (integerRadicalForm s v z) :=
  (isIntegral_intCast z).add (IsIntegral.sum _ fun c _ ↦ (isIntegral_intCast _).mul (fieldRoot_integral s c))

theorem integerRadicalForm_house (s : Finset ℕ) (v : s → ℤ) (z : ℤ) :
    house (integerRadicalForm s v z) ≤ |(z:ℝ)|+∑ c : s, |(v c:ℝ)| *Real.sqrt c.val := by
  unfold integerRadicalForm
  apply (house_add_le ..).trans
  rw [house_intCast,Int.cast_abs]
  apply add_le_add le_rfl
  apply (house_sum_le_sum_house ..).trans
  exact sum_le_sum fun c _ ↦ (house_mul_le ..).trans_eq (by rw [house_intCast,Int.cast_abs,house_root])

private theorem one_le_norm_of_integral {K : Type*} [Field K] [NumberField K]
    {x : K} (hi : IsIntegral ℤ x) (hx : x ≠ 0) : 1 ≤ ‖Algebra.norm ℚ x‖ := by
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hi)
  have hn := (Algebra.norm_ne_zero_iff (R := ℚ)).mpr hx
  change (z:ℚ) = Algebra.norm ℚ x at hz
  rw [← hz] at hn ⊢
  have hzn : z ≠ 0 := by exact_mod_cast hn
  have hab : (1:ℤ) ≤ |z| := by have := abs_pos.mpr hzn; omega
  rw [← Rat.norm_cast_real,Real.norm_eq_abs]
  exact_mod_cast hab

/-- Isolate the chosen real embedding in the nonzero integer norm. Every other
embedding is bounded at once, with the exponent from the actual field degree. -/
theorem radical_norm_separation (s : Finset ℕ) (hs : ∀ c ∈ s, 1 < c ∧ Squarefree c)
    (v : s → ℤ) (hv : ∃ c, v c ≠ 0) (z : ℤ) :
    1 ≤ |(z:ℝ)+∑ c : s, (v c:ℝ)*Real.sqrt c.val| *
      (|(z:ℝ)|+∑ c : s, |(v c:ℝ)| *Real.sqrt c.val)^(Module.finrank ℚ (radicalField s)-1) := by
  let x := integerRadicalForm s v z
  let σ : radicalField s →+* ℂ := Complex.ofRealHom.comp (radicalField s).val.toRingHom
  have he : ‖σ x‖ = |(z:ℝ)+∑ c : s, (v c:ℝ)*Real.sqrt c.val| := by
    change ‖((x.val:ℝ):ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_eq_abs]
    congr 1
    change (radicalField s).val (integerRadicalForm s v z) = _
    simp [integerRadicalForm,fieldRoot]
  have h := (one_le_norm_of_integral (integerRadicalForm_integral s v z)
    (integerRadicalForm_ne_zero s hs v hv z)).trans (norm_norm_le_norm_mul_house_pow x σ)
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg x)
    (integerRadicalForm_house s v z) _) (abs_nonneg _))

end CommonPrime
