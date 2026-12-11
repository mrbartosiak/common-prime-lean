module

public import CommonPrime.Geometric
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public section
noncomputable section
namespace CommonPrime
open Real

/-- Distinct integer squares of the two real roots force their sum to be
irrational whenever the first root is irrational. Either sign is permitted. -/
theorem irrational_root_sum {x y : ℝ} {M N : ℕ} (hx : x^2 = M) (hy : y^2 = N)
    (hi : Irrational x) (hmn : M ≠ N) : Irrational (x+y) := by
  rintro ⟨r,hr⟩
  have hr' : (r:ℝ) ≠ 0 := by
    intro h
    have hh : x = -y := by linarith
    have he : (M:ℝ) = N := by rw [← hx,← hy,hh,neg_sq]
    exact hmn (by exact_mod_cast he)
  apply hi
  refine ⟨(r^2+(M:ℚ)-N)/(2*r),?_⟩
  push_cast
  apply (div_eq_iff (mul_ne_zero (by norm_num) hr')).mpr
  rw [hr]; nlinarith only [hx,hy]

/-- Appendix A.2 lower bound for rational approximants to either signed
sum of distinct nonsquare roots. The denominator need not be reduced. -/
theorem root_pair_separation {x y : ℝ} {M N : ℕ} (hx : x^2 = M) (hy : y^2 = N)
    (hi : Irrational x) (hmn : M ≠ N) (h : ℤ) {q : ℕ} (hq : 0 < q)
    (hnear : |(h:ℝ)/q-(x+y)| ≤ 1) :
    1 ≤ (q:ℝ)^4*(1+2*|x|+2*|y|)^3*|(h:ℝ)/q-(x+y)| := by
  let t := (h:ℝ)/q
  let s := x+y
  let d := x-y
  let P : ℤ := h^4-2*((M:ℤ)+N)*h^2*q^2+((M:ℤ)-N)^2*q^4
  have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have fact : (P:ℝ) = (q:ℝ)^4*((t-s)*(t+s)*(t-d)*(t+d)) := by
    dsimp only [P,t,s,d]; push_cast; rw [← hx,← hy]; field_simp; ring
  have his : Irrational s := irrational_root_sum hx hy hi hmn
  have hid : Irrational d := by
    simpa [d,sub_eq_add_neg] using irrational_root_sum hx (show (-y)^2=N by simpa using hy) hi hmn
  have neq {u : ℝ} (hu : Irrational u) : t ≠ u := fun he ↦ hu ⟨(h:ℚ)/q,by push_cast; exact he⟩
  have hpos : P ≠ 0 := by
    have hn : (P:ℝ) ≠ 0 := by
      rw [fact]
      refine mul_ne_zero (pow_ne_zero _ hq') (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (sub_ne_zero.mpr (neq his)) ?_) (sub_ne_zero.mpr (neq hid))) ?_)
      · rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (neq his.neg)
      · rw [← sub_neg_eq_add]; exact sub_ne_zero.mpr (neq hid.neg)
    exact fun he ↦ hn (by rw [he]; norm_num)
  have hp : (1:ℝ) ≤ |(P:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |P| by have := abs_pos.mpr hpos; omega)
  let A := 1+2*|x|+2*|y|
  have ht : |t| ≤ 1+|x|+|y| := by
    have h := abs_add_le (t-s) s
    rw [sub_add_cancel] at h
    linarith only [h,hnear,abs_add_le x y]
  have hs : |s| ≤ |x|+|y| := abs_add_le _ _
  have hd : |d| ≤ |x|+|y| := abs_sub _ _
  have hplus : |t+s| ≤ A := by dsimp [A]; linarith only [abs_add_le t s,ht,hs]
  have hminus : |t-d| ≤ A := by dsimp [A]; linarith only [abs_sub t d,ht,hd]
  have hlast : |t+d| ≤ A := by dsimp [A]; linarith only [abs_add_le t d,ht,hd]
  rw [fact] at hp
  simp only [abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q)] at hp
  calc
    1 ≤ _ := hp
    _ ≤ (q:ℝ)^4*(|t-s| * A*A*A) := by gcongr
    _ = _ := by dsimp only [A,t,s]; ring

end CommonPrime
