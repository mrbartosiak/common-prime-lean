module

public import Mathlib.Analysis.SpecialFunctions.Bernstein

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset
open scoped unitInterval

/-- Bernstein approximation with arbitrary bounded test values at the grid.
The formula also gives a polynomial away from the unit interval. -/
def gridTest (n : ℕ) (g : ℝ → ℝ) (x : ℝ) :=
  ∑ k : Fin (n+1), g ((k:ℝ)/n) * ((n.choose k:ℝ)*x^k.val*(1-x)^(n-k.val))

theorem gridTest_unit (n : ℕ) (g : ℝ → ℝ) (x : I) :
    gridTest n g x = ∑ k : Fin (n+1), g (bernstein.z k) * bernstein n k x := by
  simp [gridTest,bernstein.z,bernstein_apply]

theorem gridTest_bounds (n : ℕ) {g : ℝ → ℝ} (hg : ∀ t : I, 0 ≤ g t ∧ g t ≤ 1) (x : I) :
    0 ≤ gridTest n g x ∧ gridTest n g x ≤ 1 := by
  rw [gridTest_unit]
  constructor
  · exact sum_nonneg fun k _ ↦ mul_nonneg (hg _).1 bernstein_nonneg
  · rw [← bernstein.probability n x]
    exact sum_le_sum fun k _ ↦ mul_le_of_le_one_left bernstein_nonneg (hg _).2

/-- The binomial second moment bounds the approximation uniformly, with an
explicit width η in normalized coordinates. -/
theorem gridTest_error {n : ℕ} (hn : 0 < n) (x : I) {g : ℝ → ℝ} {L η : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hg : ∀ t : I, |g t - g x| ≤ L*|(t:ℝ)-x|) :
    |gridTest n g x - g x| ≤ L*(η+1/(n:ℝ)/η) := by
  rw [gridTest_unit]
  have eq : g x = ∑ k : Fin (n+1), g x * bernstein n k x := by
    rw [← mul_sum,bernstein.probability,mul_one]
  conv_lhs => rhs; rw [eq]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  have point (k : Fin (n+1)) :
      |g (bernstein.z k)*bernstein n k x - g x*bernstein n k x| ≤
        L*(η+((x:ℝ)-(bernstein.z k:ℝ))^2/η)*bernstein n k x := by
    rw [← sub_mul,abs_mul,abs_of_nonneg bernstein_nonneg]
    apply mul_le_mul_of_nonneg_right _ bernstein_nonneg
    apply (hg _).trans (mul_le_mul_of_nonneg_left _ hL)
    rw [abs_sub_comm,show η+((x:ℝ)-(bernstein.z k:ℝ))^2/η = (η^2+((x:ℝ)-(bernstein.z k:ℝ))^2)/η by field_simp,le_div_iff₀ hη]
    nlinarith only [sq_nonneg (|((x:ℝ)-(bernstein.z k:ℝ))|-η),sq_abs ((x:ℝ)-(bernstein.z k:ℝ))]
  apply (sum_le_sum (fun k _ ↦ point k)).trans
  have var := bernstein.variance hn.ne' x
  have n0 : (0:ℝ)<n := by exact_mod_cast hn
  calc
    _ = L*(η*(∑ k : Fin (n+1), bernstein n k x) +
        (∑ k : Fin (n+1), ((x:ℝ)-(bernstein.z k:ℝ))^2*bernstein n k x)/η) := by
      simp only [div_eq_mul_inv,mul_add,mul_sum,sum_mul,← sum_add_distrib]
      apply sum_congr rfl; intro k _; ring
    _ ≤ _ := by
      rw [bernstein.probability,mul_one,var]
      gcongr
      nlinarith only [x.2.2,sq_nonneg (x:ℝ)]

theorem abs_prod_sub_prod {J : Type} (S : Finset J) (f g e : J → ℝ)
    (hf : ∀ j ∈ S, |f j| ≤ 1) (hg : ∀ j ∈ S, |g j| ≤ 1)
    (herr : ∀ j ∈ S, |f j-g j| ≤ e j) :
    |(∏ j ∈ S, f j)-(∏ j ∈ S, g j)| ≤ ∑ j ∈ S, e j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    simp only [prod_insert hj,sum_insert hj]
    have mem {k} (hk : k ∈ S) := mem_insert_of_mem (b := j) hk
    have old := ih (fun k hk ↦ hf k (mem hk)) (fun k hk ↦ hg k (mem hk)) (fun k hk ↦ herr k (mem hk))
    have gs : |∏ k ∈ S, g k| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ ↦ abs_nonneg _) (fun k hk ↦ hg k (mem hk))
    have eq : f j*(∏ k ∈ S, f k)-g j*(∏ k ∈ S, g k) =
        (f j-g j)*(∏ k ∈ S, g k)+f j*((∏ k ∈ S, f k)-(∏ k ∈ S, g k)) := by ring
    rw [eq]
    apply (abs_add_le ..).trans
    simp only [abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) gs).trans (herr j (mem_insert_self ..)))
      ((mul_le_of_le_one_left (abs_nonneg _) (hf j (mem_insert_self ..))).trans old)

end CommonPrime
