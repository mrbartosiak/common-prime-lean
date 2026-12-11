module

public import CommonPrime.Boundary
public import CommonPrime.DyadicCensus

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset Census

/-- Count a thin closed annulus at integral squared radius, keeping every
boundary representation. The bound is uniform in the center and thickness. -/
theorem annulus_shell_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X w : ℕ, w < X →
       (∑ n ∈ Icc (X-w) (X+w), (r₂ n:ℝ)) ≤ C*(2*(w:ℝ)+1)*(X+w:ℕ)^δ := by
  obtain ⟨C,hC,h⟩ := divisor_subpower hδ
  refine ⟨4*C,by positivity,?_⟩; intro X w hw
  let S := Icc (X-w) (X+w)
  have he : S.card=2*w+1 := by rw [Nat.card_Icc]; omega
  calc
    _ ≤ ∑ _ ∈ S, (4*C)*((X+w:ℕ):ℝ)^δ := by
      apply sum_le_sum; intro n hn
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
      have hp : n ≠ 0 := by omega
      have hr : (r₂ n:ℝ) ≤ 4*n.divisors.card := by exact_mod_cast r₂_le_four_divisors hp
      calc
        _ ≤ 4*(C*(n:ℝ)^δ) := hr.trans (mul_le_mul_of_nonneg_left (h n hp) (by norm_num))
        _ ≤ _ := by rw [mul_assoc]; gcongr
    _ = _ := by simp [he]; ring

/-- Whenever translation changes closed-disk membership, the unshifted
squared norm lies within 2 R ρ + ρ² of the boundary. -/
theorem translated_disk_shell {x y u v R ρ : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ)
    (huv : u^2+v^2 ≤ ρ^2)
    (h : (x^2+y^2 ≤ R^2 ∧ R^2 < (x+u)^2+(y+v)^2) ∨
      ((x+u)^2+(y+v)^2 ≤ R^2 ∧ R^2 < x^2+y^2)) :
    |x^2+y^2-R^2| ≤ 2*R*ρ+ρ^2 := by
  have dot (s t : ℝ) (hst : s^2+t^2 ≤ R^2) : |s*u+t*v| ≤ R*ρ := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hR hρ)).mp
    rw [sq_abs,mul_pow]
    nlinarith only [mul_le_mul hst huv (by positivity : 0 ≤ u^2+v^2) (sq_nonneg R),sq_nonneg (s*v-t*u)]
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_nonpos (by linarith)]
    nlinarith only [h₂,huv,(le_abs_self (x*u+y*v)).trans (dot x y h₁)]
  · rw [abs_of_nonneg (by linarith)]
    have hh := (neg_abs_le ((x+u)*u+(y+v)*v)).trans' (neg_le_neg (dot (x+u) (y+v) h₁))
    nlinarith only [hh,h₁,huv]

/-- Every lattice point affected by a small shift is in this finite family
of integer shells. The ceiling rounds outward at both endpoints. -/
theorem translated_disk_shell_index {X : ℕ} (x y : ℤ) {u v ρ : ℝ} (hρ : 0 ≤ ρ)
    (huv : u^2+v^2 ≤ ρ^2)
    (h : (((x:ℝ)^2+(y:ℝ)^2 ≤ X) ∧ (X:ℝ) < (x+u)^2+(y+v)^2) ∨
      ((x+u)^2+(y+v)^2 ≤ X ∧ (X:ℝ) < (x:ℝ)^2+(y:ℝ)^2)) :
    let w := ⌈2*Real.sqrt X*ρ+ρ^2⌉₊
    (x^2+y^2).toNat ∈ Icc (X-w) (X+w) := by
  let w := ⌈2*Real.sqrt X*ρ+ρ^2⌉₊
  let n := (x^2+y^2).toNat
  have hn : (n:ℝ) = (x:ℝ)^2+(y:ℝ)^2 := by
    have hh := Int.toNat_of_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y))
    dsimp [n]; exact_mod_cast hh
  have hh := translated_disk_shell (x := (x:ℝ)) (y := (y:ℝ)) (Real.sqrt_nonneg (X:ℝ)) hρ huv
    (by simpa only [Real.sq_sqrt (Nat.cast_nonneg X)] using h)
  rw [Real.sq_sqrt (Nat.cast_nonneg X),← hn] at hh
  have hw : 2*Real.sqrt X*ρ+ρ^2 ≤ w := Nat.le_ceil _
  obtain ⟨hl,hu⟩ := abs_le.mp (hh.trans hw)
  have hl' : X ≤ n+w := by exact_mod_cast (show (X:ℝ) ≤ n+w by linarith)
  have hu' : n ≤ X+w := by exact_mod_cast (show (n:ℝ) ≤ X+w by linarith)
  exact mem_Icc.mpr ⟨by omega,hu'⟩

end CommonPrime
