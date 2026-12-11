module

public import CommonPrime.Grid
public import CommonPrime.ProductBound

@[expose] public section
noncomputable section
namespace CommonPrime.Grid
open Finset MeasureTheory Filter
open scoped Topology Real

def zPrefix (s : ℝ) (M : ℕ) := ∑ i ∈ range M, ((i+1:ℕ):ℝ)^(-s)
def βterm (i : ℕ) := ((2*i+1:ℕ):ℝ)^(-(3/2:ℝ))
def βprefix (M : ℕ) := ∑ i ∈ range M, (-1:ℝ)^i * βterm i
def productPrefix (M : ℕ) := ∏ i ∈ range M, (1+splitExcess (i+1))

theorem z_grid (M : ℕ) :
    ((totals M).z : ℝ) ≤ G*zPrefix (3/2) M ∧
    G*zPrefix (3/2) M ≤ (totals M).z + (M:ℝ) := by
  induction M with
  | zero => simp [totals,zPrefix]
  | succ k ih =>
    obtain ⟨hl,hu⟩ := floor_rpow_bounds G (k+1) (by omega)
    simp only [totals,step,zPrefix,sum_range_succ,Nat.cast_add,Nat.cast_one,mul_add] at ih hl hu ⊢
    simp only [root,checkedSqrt_eq]
    constructor <;> linarith

theorem cube_grid (M : ℕ) :
    ((totals M).z3 : ℝ) ≤ G*zPrefix 3 M ∧ G*zPrefix 3 M ≤ (totals M).z3 + (M:ℝ) := by
  induction M with
  | zero => simp [totals,zPrefix]
  | succ k ih =>
    obtain ⟨hl,hu⟩ := quotient_bounds G ((k+1)^3) (by positivity)
    simp only [totals,step,zPrefix,sum_range_succ,Nat.cast_add,Nat.cast_one,mul_add] at ih ⊢
    push_cast at hl hu ⊢
    simp only [Real.rpow_neg (by positivity : 0 ≤ (k:ℝ)+1), Real.rpow_ofNat,div_eq_mul_inv] at *
    constructor <;> linarith

theorem beta_grid (M : ℕ) :
    ((totals M).plus : ℝ) - (totals M).minus - M ≤ G*βprefix M ∧
    G*βprefix M ≤ (totals M).plus - ((totals M).minus : ℝ) + M := by
  induction M with
  | zero => simp [totals,βprefix]
  | succ k ih =>
    have h := floor_rpow_bounds G (2*k+1) (by omega)
    by_cases he : Even k
    · have h₁ : (k+1)%2 = 1 := by rw [Nat.even_iff] at he; omega
      simp only [totals,step,h₁,↓reduceIte,Nat.one_ne_zero,add_zero,βprefix,sum_range_succ,
        he.neg_one_pow,one_mul,mul_add,root,checkedSqrt_eq,βterm,Nat.cast_add,Nat.cast_one] at ih ⊢
      push_cast at ih h ⊢; constructor <;> linarith [ih.1,ih.2,h.1,h.2]
    · have ho := Nat.not_even_iff_odd.mp he
      have h₀ : (k+1)%2 = 0 := by rw [Nat.odd_iff] at ho; omega
      simp only [totals,step,h₀,↓reduceIte,Nat.zero_ne_one,add_zero,βprefix,sum_range_succ,
        ho.neg_one_pow,neg_one_mul,mul_add,root,checkedSqrt_eq,βterm,Nat.cast_add,Nat.cast_one] at ih ⊢
      push_cast at ih h ⊢; constructor <;> linarith [ih.1,ih.2,h.1,h.2]

theorem product_grid (M : ℕ) :
    ((totals M).lo : ℝ) ≤ G*productPrefix M ∧ G*productPrefix M ≤ (totals M).hi := by
  induction M with
  | zero => simp [totals,productPrefix]
  | succ k ih =>
    let n := k+1
    change ((step (totals k) n).lo:ℝ) ≤ _ ∧ _ ≤ ((step (totals k) n).hi:ℝ)
    simp only [productPrefix,prod_range_succ] at ih ⊢
    by_cases hp : n%4 = 1 ∧ n.Prime
    · have h5 : 5 ≤ n := by have := hp.2.two_le; omega
      let d := (n^3-1)^2
      let u := d+8*n^3
      have hpow : 1 < n^3 := one_lt_pow₀ (by omega) (by decide)
      have h₁ : 1 ≤ n^3 := hpow.le
      have hd : 0 < d := by dsimp [d]; exact pow_pos (Nat.sub_pos_of_lt hpow) _
      have he : 1+splitExcess n = (u:ℝ)/d := by
        unfold splitExcess; rw [ite_eq_left hp]; simp only [u,d,Nat.cast_add,Nat.cast_pow,
          Nat.cast_sub h₁,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat]
        have h : (0:ℝ) < d := by exact_mod_cast hd
        push_cast [d,Nat.cast_sub h₁] at h
        rw [eq_div_iff (ne_of_gt h),add_mul,one_mul,div_mul_cancel₀ _ (ne_of_gt h)]
      change ((step (totals k) n).lo:ℝ) ≤ ↑G*((∏ i ∈ range k, (1+splitExcess (i+1)))*(1+splitExcess n)) ∧ _
      have h := product_rounding (u := u) hd ih.1 ih.2
      simpa only [step,primeTest_iff,hp,true_and,↓reduceIte,he,mul_div_assoc,mul_assoc,n] using h
    · simpa only [step,primeTest_iff,splitExcess,hp,n,↓reduceIte,add_zero,mul_one] using ih

end CommonPrime.Grid
