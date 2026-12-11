module

public import CommonPrime.RootSeparation
public import CommonPrime.DyadicCensus
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Census

/-- Uniform algebraic isolation for the lower-band sum and difference
frequencies. Only the zero difference is excluded. -/
theorem low_frequency_separation {a m n : ℕ} (ha : 0 < a) {B : ℝ} (hB : 1 ≤ B)
    (hm : Real.sqrt m ≤ B) (hn : Real.sqrt n ≤ B) (hi : ¬IsSquare (a*m))
    {α : ℝ} (hα : α = lambda a m + lambda a n ∨ (m ≠ n ∧ α = lambda a m - lambda a n))
    (h : ℤ) {q : ℕ} (hq : 0 < q) (hnear : |(h:ℝ)/q-α| ≤ 1) :
    1 ≤ (q:ℝ)^4*((1+4*Real.sqrt a)*B)^3*|(h:ℝ)/q-α| := by
  let x := lambda a m
  let y := lambda a n
  have xs : x^2 = (a*m:ℕ) := by change Real.sqrt _ ^2 = _; rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
  have ys : y^2 = (a*n:ℕ) := by change Real.sqrt _ ^2 = _; rw [Real.sq_sqrt (by positivity)]; push_cast; rfl
  have ix : Irrational x := by
    change Irrational (Real.sqrt ((a:ℝ)*m))
    rw [← Nat.cast_mul]; exact irrational_sqrt_natCast_iff.mpr hi
  have bound (k : ℕ) (hk : Real.sqrt k ≤ B) : |lambda a k| ≤ Real.sqrt a * B := by
    unfold lambda; rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_mul (Nat.cast_nonneg _)]
    gcongr
  have hx := bound m hm
  have hy := bound n hn
  have cap (u v : ℝ) (hu : 1+2*|u|+2*|v| ≤ (1+4*Real.sqrt a)*B)
      (hs : 1 ≤ (q:ℝ)^4*(1+2*|u|+2*|v|)^3*|(h:ℝ)/q-α|) :
      1 ≤ (q:ℝ)^4*((1+4*Real.sqrt a)*B)^3*|(h:ℝ)/q-α| := by
    apply hs.trans; gcongr
  by_cases he : m = n
  · subst n
    have hα' : α = 2*x := by rcases hα with h | ⟨hne,_⟩; exact h.trans (two_mul x).symm; contradiction
    rw [hα'] at hnear ⊢
    have hmn : 4*(a*m) ≠ 0 := by
      intro hz; have : a*m = 0 := by omega
      apply hi; rw [this]; exact ⟨0,by simp⟩
    have h := root_pair_separation (M := 4*(a*m)) (N := 0)
      (x := 2*x) (y := 0) (by push_cast at xs ⊢; nlinarith only [xs]) (by norm_num)
      (by simpa using ix.natCast_mul (m := 2) (by decide)) hmn h hq (by simpa using hnear)
    simp only [add_zero,abs_zero,mul_zero] at h
    apply h.trans; gcongr
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    change |x| ≤ _ at hx; nlinarith only [hB,hx]
  · have hmn : a*m ≠ a*n := fun e ↦ he (Nat.eq_of_mul_eq_mul_left ha e)
    rcases hα with h | ⟨_,h⟩
    · change α = x+y at h
      apply cap x y (by change |x| ≤ _ at hx; change |y| ≤ _ at hy; nlinarith only [hx,hy,hB])
      rw [h] at hnear ⊢; exact root_pair_separation xs ys ix hmn _ hq hnear
    · change α = x-y at h
      apply cap x (-y) (by rw [abs_neg]; change |x| ≤ _ at hx; change |y| ≤ _ at hy; nlinarith only [hx,hy,hB])
      rw [h,sub_eq_add_neg] at hnear ⊢
      exact root_pair_separation xs (by simpa using ys : (-y)^2=(a*n:ℕ)) ix hmn _ hq hnear

/-- Dirichlet with the denominator lower bound used in Appendix A.2.
The rational value carries its reduced numerator and positive denominator. -/
theorem low_frequency_approximant {a m n : ℕ} (ha : 0 < a) {B : ℝ} (hB : 1 ≤ B)
    (hm : Real.sqrt m ≤ B) (hn : Real.sqrt n ≤ B) (hi : ¬IsSquare (a*m))
    {α : ℝ} (hα : α = lambda a m + lambda a n ∨ (m ≠ n ∧ α = lambda a m - lambda a n))
    {Q : ℕ} (hQ : 0 < Q) : ∃ t : ℚ, t.den ≤ Q ∧
      |α-t| ≤ 1/(((Q:ℝ)+1)*t.den) ∧ (Q:ℝ)+1 ≤ (((1+4*Real.sqrt a)*B)*t.den)^3 := by
  obtain ⟨t,ht,hd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  refine ⟨t,hd,ht,?_⟩
  let d : ℝ := t.den
  let A := (1+4*Real.sqrt a)*B
  have hp : (0:ℝ) < d := by dsimp only [d]; exact_mod_cast t.pos
  have h₁ : (1:ℝ) ≤ d := by dsimp only [d]; exact_mod_cast t.pos
  have hq : (0:ℝ) < Q+1 := by positivity
  have ht' : |(t:ℝ)-α| ≤ 1 := by
    rw [abs_sub_comm]; apply ht.trans; apply (div_le_one (by positivity)).mpr
    change 1 ≤ ((Q:ℝ)+1)*d
    nlinarith [Nat.cast_nonneg (α := ℝ) Q]
  have hlow := low_frequency_separation ha hB hm hn hi hα t.num t.pos (by rwa [← Rat.cast_def])
  rw [← Rat.cast_def,abs_sub_comm] at hlow
  have hh : 1 ≤ d^4*A^3*(1/(((Q:ℝ)+1)*d)) :=
    hlow.trans (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [mul_one_div,le_div_iff₀ (mul_pos hq hp),one_mul] at hh
  change _ ≤ (A*d)^3
  apply le_of_mul_le_mul_right _ hp
  nlinarith only [hh]

end CommonPrime
