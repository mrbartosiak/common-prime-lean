module

public import CommonPrime.FejerCoefficients
public import CommonPrime.BlockWeights

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset Census

local instance (n : ℕ) : Fintype (Rep n) := Fintype.ofFinite _

def planeFactor (L : ℕ) (z : ℤ × ℤ) := fejerFactor L z.1*fejerFactor L z.2
def radialFejer (L n : ℕ) :=
  if r₂ n=0 then (1:ℝ) else (∑ z : Rep n, planeFactor L z.val)/r₂ n

theorem planeFactor_bounds (L : ℕ) (z : ℤ × ℤ) : 0 ≤ planeFactor L z ∧ planeFactor L z ≤ 1 := by
  obtain ⟨hl,hu⟩ := fejerFactor_bounds L z.1
  obtain ⟨hl',hu'⟩ := fejerFactor_bounds L z.2
  exact ⟨mul_nonneg hl hl',(mul_le_mul hu hu' hl' zero_le_one).trans_eq (one_mul 1)⟩

theorem radialFejer_bounds (L n : ℕ) : 0 ≤ radialFejer L n ∧ radialFejer L n ≤ 1 := by
  by_cases hn : r₂ n=0
  · simp [radialFejer,hn]
  have hp : (0:ℝ)<r₂ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [radialFejer,ite_eq_right hn]
  constructor
  · exact div_nonneg (sum_nonneg fun z _ ↦ (planeFactor_bounds L z.val).1) hp.le
  · apply (div_le_one hp).mpr
    apply (sum_le_sum (g := fun _ ↦ (1:ℝ)) (fun z _ ↦ (planeFactor_bounds L z.val).2)).trans_eq
    simp [r₂,Nat.card_eq_fintype_card]

theorem radialFejer_sum (L n : ℕ) : ∑ z : Rep n, planeFactor L z.val = r₂ n*radialFejer L n := by
  by_cases hn : r₂ n=0
  · have hh : Fintype.card (Rep n)=0 := by simpa [r₂,Nat.card_eq_fintype_card] using hn
    have : IsEmpty (Rep n) := Fintype.card_eq_zero_iff.mp hh
    simp [hn]
  · simp [radialFejer,hn,field]

theorem radialFejer_loss {L : ℕ} (hL : 0<L) (n : ℕ) :
    1-radialFejer L n ≤ 2*Real.sqrt n/L := by
  by_cases hn : r₂ n=0
  · simp [radialFejer,hn]; positivity
  have hp : (0:ℝ)<r₂ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have coord (z : Rep n) : (z.val.1.natAbs:ℝ)≤ Real.sqrt n ∧ (z.val.2.natAbs:ℝ)≤ Real.sqrt n := by
    have he : (z.val.1:ℝ)^2+(z.val.2:ℝ)^2=n := by exact_mod_cast z.property
    have a (k : ℤ) (hk : (k:ℝ)^2 ≤ n) : (k.natAbs:ℝ) ≤ Real.sqrt n := by
      rw [Nat.cast_natAbs,Int.cast_abs]
      exact (sq_le_sq.mp (by simpa only [Real.sq_sqrt (Nat.cast_nonneg n)] using hk : (k:ℝ)^2≤(Real.sqrt n)^2)).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _))
    exact ⟨a _ (by linarith [sq_nonneg (z.val.2:ℝ)]),a _ (by linarith [sq_nonneg (z.val.1:ℝ)])⟩
  have single (z : Rep n) : 1-planeFactor L z.val ≤ 2*Real.sqrt n/L := by
    have h₁ := fejerFactor_loss hL z.val.1
    have h₂ := fejerFactor_loss hL z.val.2
    have hm := mul_nonneg (sub_nonneg.mpr (fejerFactor_bounds L z.val.1).2) (sub_nonneg.mpr (fejerFactor_bounds L z.val.2).2)
    have hle := div_le_div_of_nonneg_right (add_le_add (coord z).1 (coord z).2) (Nat.cast_nonneg (α := ℝ) L)
    rw [add_div,add_div] at hle
    unfold planeFactor; rw [mul_div_assoc]; nlinarith only [h₁,h₂,hm,hle]
  have sum := sum_le_sum (s := (univ : Finset (Rep n))) (fun z _ ↦ single z)
  rw [sum_sub_distrib,radialFejer_sum] at sum
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at sum
  have he : Fintype.card (Rep n)=r₂ n := Nat.card_eq_fintype_card.symm
  rw [he] at sum
  apply le_of_mul_le_mul_left _ hp
  linarith only [sum]

theorem shell_reciprocal_sum {δ : ℝ} (hδ : 0<δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
    ∑ n ∈ Icc 1 N, (r₂ n:ℝ)/n ≤ C*(N:ℝ)^δ*(1+Real.log N) := by
  obtain ⟨C,hC,h⟩ := divisor_subpower hδ
  refine ⟨4*C,by positivity,?_⟩; intro N
  have hh := harmonic_le_one_add_log N
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  calc
    _ ≤ ∑ n ∈ Icc 1 N, (4*C*(N:ℝ)^δ)*(n:ℝ)⁻¹ := by
      apply sum_le_sum; intro n hn
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      have hR : (r₂ n:ℝ) ≤ 4*n.divisors.card := by exact_mod_cast r₂_le_four_divisors (by omega : n≠0)
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply hR.trans
      have hd := (h n (by omega)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hu : (n:ℝ)≤N) hδ.le) hC)
      nlinarith only [hd]
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hh (by positivity)

end CommonPrime
