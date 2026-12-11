module

public import CommonPrime.Representation
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Int.ModEq
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
namespace CommonPrime.Census
open Finset

/-- The arithmetic key is valid for sums, including their diagonal, and for ordered differences. -/
def v (a j m n : ℤ) := a*(m-n)-j^2
def discriminant (a j m n : ℤ) := v a j m n ^ 2 - 4*a*j^2*n

theorem root_congruence (a j m n : ℤ) :
    v a j m n ^ 2 ≡ discriminant a j m n [ZMOD 4*a*j^2] := by
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-n, by unfold discriminant; ring⟩

theorem recover (a j m n : ℤ) (ha : a ≠ 0) (hj : j ≠ 0) :
    (v a j m n^2-discriminant a j m n)/(4*a*j^2) = n ∧
      n+(v a j m n+j^2)/a = m := by
  constructor
  · rw [discriminant, sub_sub_cancel]; apply Int.mul_ediv_cancel_left; positivity
  · rw [v, sub_add_cancel, Int.mul_ediv_cancel_left _ ha]; ring

theorem key_injective (a j : ℤ) (ha : a ≠ 0) (hj : j ≠ 0) :
    Function.Injective (fun p : ℤ × ℤ ↦ (v a j p.1 p.2,discriminant a j p.1 p.2)) := by
  rintro ⟨m,n⟩ ⟨m',n'⟩ h
  obtain ⟨hv,hd⟩ := Prod.ext_iff.mp h
  dsimp at hv hd
  obtain ⟨hn,hm⟩ := recover a j m n ha hj
  obtain ⟨hn',hm'⟩ := recover a j m' n' ha hj
  rw [hv,hd,hn'] at hn
  rw [hv,← hn,hm'] at hm
  exact Prod.ext hm.symm hn.symm

theorem discriminant_ne_zero {a m n : ℕ} {j : ℤ} (hj : j ≠ 0)
    (hn : ¬ IsSquare (a*n)) : discriminant a j m n ≠ 0 := by
  intro hd
  apply hn
  apply Int.isSquare_natCast_iff.mp
  apply IsSquare.of_mul_right (y := (2*j)*(2*j)) (by aesop) _ (IsSquare.mul_self _)
  refine ⟨v a j m n, ?_⟩
  unfold discriminant at hd
  push_cast; nlinarith only [hd]

/-- At nearest integer zero, an ordered difference has a short interval of possible indices. -/
theorem zero_gap {a m n : ℕ} {K u : ℝ} (hmn : n < m)
    (hm : Real.sqrt (a*m) ≤ K) (hn : Real.sqrt (a*n) ≤ K)
    (hnear : Real.sqrt (a*m) - Real.sqrt (a*n) ≤ u) :
    1 ≤ m-n ∧ (a : ℝ) * (m-n : ℝ) ≤ 2*K*u := by
  have hm₂ := Real.sq_sqrt (show (0:ℝ) ≤ a*m by positivity)
  have hn₂ := Real.sq_sqrt (show (0:ℝ) ≤ a*n by positivity)
  have hpos : 0 ≤ Real.sqrt (a*m) - Real.sqrt (a*n) := sub_nonneg.mpr
    (Real.sqrt_le_sqrt (by gcongr))
  constructor
  · omega
  · calc
      _ = (Real.sqrt (a*m)-Real.sqrt (a*n))*(Real.sqrt (a*m)+Real.sqrt (a*n)) := by
        nlinarith only [hm₂,hn₂]
      _ ≤ u*(2*K) := mul_le_mul hnear (by linarith) (by positivity) (hpos.trans hnear)
      _ = _ := mul_comm _ _

/-- The two signs of the radical use the same integer discriminant. -/
theorem discriminant_factor (a j m n : ℤ) (r : ℝ) (hr : r^2 = (a : ℝ)*n) :
    (discriminant a j m n : ℝ) =
      ((v a j m n : ℝ)-2*j*r)*((v a j m n : ℝ)+2*j*r) := by
  unfold discriminant
  push_cast; nlinarith only [congrArg (fun x : ℝ ↦ 4*(j:ℝ)^2*x) hr]

/-- The finite weighted sum survives reindexing by the congruence key. -/
theorem reindex_weight (a j : ℤ) (ha : a ≠ 0) (hj : j ≠ 0)
    (pairs : Finset (ℤ × ℤ)) (w : ℤ → ℝ) :
    ∑ p ∈ pairs, w p.1 * w p.2 =
      ∑ q ∈ pairs.image (fun p ↦ (v a j p.1 p.2,discriminant a j p.1 p.2)),
        let n := (q.1^2-q.2)/(4*a*j^2)
        w (n+(q.1+j^2)/a) * w n := by
  rw [Finset.sum_image (key_injective a j ha hj).injOn]
  apply Finset.sum_congr rfl
  rintro ⟨m,n⟩ _
  simp only [(recover a j m n ha hj).1,(recover a j m n ha hj).2]

private theorem quartic_bound {x y j K u : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K)
    (hj : 1 ≤ j) (hu : 0 ≤ u) (hu' : u ≤ 1) (hK : 1 ≤ K) (h : |x+y-j| ≤ u) :
    |(x+y-j)*(x+y+j)*(x-y-j)*(x-y+j)| ≤ 75*j*K^2*u := by
  rw [abs_le] at hx hy h
  have hj' : j ≤ 3*K := by linarith
  have h₁ : |x+y-j| ≤ u := abs_le.mpr h
  have h₂ : |x+y+j| ≤ 3*j := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |x-y-j| ≤ 5*K := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₄ : |x-y+j| ≤ 5*K := abs_le.mpr ⟨by linarith, by linarith⟩
  simp only [abs_mul]
  calc
    _ ≤ u*(3*j)*(5*K)*(5*K) := by gcongr
    _ = _ := by ring

/-- Both signs, with no restriction on the sum diagonal. K here bounds the scaled roots. -/
theorem discriminant_window {a m n : ℕ} {j : ℤ} {K u : ℝ} (hj : 1 ≤ j)
    (hK : 1 ≤ K) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hm : Real.sqrt (a*m) ≤ K) (hn : Real.sqrt (a*n) ≤ K)
    (hnear : |Real.sqrt (a*m)+Real.sqrt (a*n)-j| ≤ u ∨
      |Real.sqrt (a*m)-Real.sqrt (a*n)-j| ≤ u) :
    |(discriminant a j m n : ℝ)| ≤ 75*(j:ℝ)*K^2*u := by
  let x := Real.sqrt ((a:ℝ)*m)
  let y := Real.sqrt ((a:ℝ)*n)
  have hx₂ : x^2 = (a:ℝ)*m := Real.sq_sqrt (by positivity)
  have hy₂ : y^2 = (a:ℝ)*n := Real.sq_sqrt (by positivity)
  have hx : |x| ≤ K := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hm
  have hy : |y| ≤ K := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hn
  have he : (discriminant a j m n : ℝ) =
      (x+y-j)*(x+y+j)*(x-y-j)*(x-y+j) := by
    unfold discriminant v
    push_cast
    calc
      _ = ((x^2-y^2-(j:ℝ)^2)^2 - 4*(j:ℝ)^2*y^2) := by rw [hx₂,hy₂]; ring
      _ = _ := by ring
  rw [he]
  rcases hnear with h | h
  · exact quartic_bound hx hy (by exact_mod_cast hj) hu hu' hK h
  · have hb := quartic_bound (x := x) (y := -y) (j := (j:ℝ)) hx (by rwa [abs_neg])
        (by exact_mod_cast hj) hu hu' hK (by simpa [sub_eq_add_neg,x,y] using h)
    convert hb using 2; ring

private theorem root_key_bound {x y j K u : ℝ} (hx : |x| ≤ K) (hy : |y| ≤ K)
    (hj : 1 ≤ j) (hu : 0 ≤ u) (hu' : u ≤ 1) (hK : 1 ≤ K) (h : |x+y-j| ≤ u) :
    |x^2-y^2-j^2| ≤ 7*j*K := by
  have hxy := abs_le.mp h
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hj' : j ≤ 3*K := by linarith
  have hh : |x-y+j| ≤ 5*K := abs_le.mpr ⟨by linarith,by linarith⟩
  have ht : |2*j*y| ≤ 2*j*K := by
    rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 2*j)]; gcongr
  calc
    _ = |(x+y-j)*(x-y+j)-2*j*y| := by congr 1; ring
    _ ≤ |(x+y-j)*(x-y+j)|+|2*j*y| := abs_sub _ _
    _ ≤ u*(5*K)+2*j*K := by rw [abs_mul]; gcongr
    _ ≤ 7*j*K := by nlinarith only [mul_nonneg (by linarith : 0 ≤ j-u) (by linarith : 0 ≤ K)]

theorem key_window {a m n : ℕ} {j : ℤ} {K u : ℝ} (hj : 1 ≤ j)
    (hK : 1 ≤ K) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hm : Real.sqrt (a*m) ≤ K) (hn : Real.sqrt (a*n) ≤ K)
    (hnear : |Real.sqrt (a*m)+Real.sqrt (a*n)-j| ≤ u ∨
      |Real.sqrt (a*m)-Real.sqrt (a*n)-j| ≤ u) :
    |(v a j m n : ℝ)| ≤ 7*(j:ℝ)*K := by
  let x := Real.sqrt ((a:ℝ)*m)
  let y := Real.sqrt ((a:ℝ)*n)
  have he : (v a j m n : ℝ) = x^2-y^2-(j:ℝ)^2 := by
    unfold v; push_cast
    rw [Real.sq_sqrt (by positivity : 0 ≤ (a:ℝ)*m),Real.sq_sqrt (by positivity : 0 ≤ (a:ℝ)*n)]
    ring
  have hx : |x| ≤ K := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hm
  have hy : |y| ≤ K := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hn
  rw [he]
  rcases hnear with h | h
  · exact root_key_bound hx hy (by exact_mod_cast hj) hu hu' hK h
  · have hh := root_key_bound (x := x) (y := -y) (j := (j:ℝ)) hx (by rwa [abs_neg])
        (by exact_mod_cast hj) hu hu' hK (by simpa [sub_eq_add_neg,x,y] using h)
    simpa only [neg_sq] using hh

end CommonPrime.Census
