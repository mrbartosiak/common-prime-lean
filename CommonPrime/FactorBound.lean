module

public import Mathlib.Data.Nat.Factorization.Basic

public section
namespace CommonPrime

theorem exponent_le_pow (e : ℕ) : e+1 ≤ 2^e := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ]; omega

theorem small_factor (d : ℕ) (hd : 0 < d) (e : ℕ) : (e+1)^d ≤ d^d * 2^e := by
  have h : e+1 ≤ d * 2^(e/d) :=
    (show e+1 ≤ d*(e/d+1) by rw [Nat.mul_add_one]; have := Nat.mod_add_div e d; have := Nat.mod_lt e hd; omega).trans
      (Nat.mul_le_mul_left d (exponent_le_pow _))
  calc
    (e+1)^d ≤ (d*2^(e/d))^d := Nat.pow_le_pow_left h _
    _ = d^d * 2^(e/d*d) := by rw [mul_pow,pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self e d))

end CommonPrime
