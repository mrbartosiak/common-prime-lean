module

public import CommonPrime.Prediction

@[expose] public section
noncomputable section
namespace CommonPrime
open MeasureTheory Filter Set
open scoped Real Topology

def squareEnergy (a n : ℕ) : ℝ := if IsSquare (a*n) then weight n^2 else 0
def randomEnergy (a n : ℕ) : ℝ := weight n^2 - squareEnergy a n
def S : ℝ := π^2 * ∑' n, weight n^2
def A : ℝ := π^2 * ∑' k : ℕ, weight (k^2)^2

private theorem squareEnergy_summable (a : ℕ) : Summable (squareEnergy a) := by
  apply Summable.of_nonneg_of_le _ _ weight_energy
  all_goals intro n; unfold squareEnergy; split_ifs <;> first | positivity | rfl

theorem norm_centered_sq {a : ℕ} (ha : 0 < a) :
    2 * ‖centered a‖^2 = ∑' n, randomEnergy a n := by
  have he (H : ℕ) : 2*‖prefixL a H‖^2 = ∑ i ∈ Finset.range H, randomEnergy a (i+1) := by
    rw [← real_inner_self_eq_norm_sq, prefixL, inner_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [sum_inner, Finset.sum_eq_single_of_mem j hj]
    · rw [inner_mode ha (by omega) (by omega)]
      have hc := (parts_spec (a*(j+1))).2
      have hp := Nat.pos_of_ne_zero hc.1.ne_zero
      unfold randomEnergy squareEnergy
      by_cases h : IsSquare (a*(j+1))
      · simp [(hc.2.mpr h), h]
      · have : 1 < radical (a*(j+1)) := by
          have hne := mt hc.2.mp h; omega
        simp [h,this]; ring
    · intro i _ hij
      simp [inner_mode ha (Nat.succ_pos i) (Nat.succ_pos j),hij]
  have hsum : Summable (randomEnergy a) := weight_energy.sub (squareEnergy_summable a)
  have hlo := (tendsto_const_nhds (x := (2 : ℝ))).mul ((centered_tendsto ha).norm.pow 2)
  have hhi := (hsum.comp_injective Nat.succ_injective).hasSum.tendsto_sum_nat
  rw [hsum.tsum_eq_zero_add]
  have h₀ : randomEnergy a 0 = 0 := by simp [randomEnergy,squareEnergy,weight,Real.zero_rpow]
  rw [h₀,zero_add]
  exact tendsto_nhds_unique (hlo.congr (fun H ↦ he H)) hhi

private theorem twice_square_iff (n : ℕ) : IsSquare (2*n) ↔ ∃ k, n = 2*k^2 := by
  constructor
  · rintro ⟨m,hm⟩
    have he : Even (m*m) := ⟨n,by omega⟩
    obtain ⟨k,hk⟩ := (Nat.even_mul.mp he).elim id id
    exact ⟨k,by rw [hk] at hm; nlinarith only [hm]⟩
  · rintro ⟨k,rfl⟩; exact ⟨2*k,by ring⟩

private theorem squareEnergy_one :
    ∑' n, squareEnergy 1 n = ∑' k : ℕ, weight (k^2)^2 := by
  let f (k : ℕ) := k^2
  have hi : Function.Injective f := fun m n h ↦ by change m^2 = n^2 at h; nlinarith
  rw [← hi.tsum_eq (f := squareEnergy 1)]
  · apply tsum_congr; intro k; simp [squareEnergy,f,IsSquare.mul_self,sq]
  · intro n hn
    by_contra h
    have hns : ¬IsSquare n := fun ⟨k,hk⟩ ↦ h ⟨k,by simpa [f,sq] using hk.symm⟩
    exact hn (by simp [squareEnergy,hns])

private theorem squareEnergy_two :
    ∑' n, squareEnergy 2 n = b^2 * ∑' k : ℕ, weight (k^2)^2 := by
  let f (k : ℕ) := 2*k^2
  have hi : Function.Injective f := fun m n h ↦ by change 2*m^2 = 2*n^2 at h; nlinarith
  rw [← hi.tsum_eq (f := squareEnergy 2), ← tsum_mul_left]
  · apply tsum_congr; intro k
    simp [squareEnergy,twice_square_iff,f,weight_double,mul_pow]
  · intro n hn
    by_contra h
    have hns : ¬IsSquare (2*n) := fun hsq ↦ h (by
      obtain ⟨k,hk⟩ := (twice_square_iff n).mp hsq
      exact ⟨k,hk.symm⟩)
    exact hn (by simp [squareEnergy,hns])

theorem scaled_variances :
    2*π^2*‖centered 1‖^2 = S-A ∧ 2*π^2*‖centered 2‖^2 = S-b^2*A := by
  have he (a : ℕ) (ha : 0 < a) := norm_centered_sq ha
  have hx := he 1 (by decide)
  have hy := he 2 (by decide)
  unfold randomEnergy at hx hy
  rw [weight_energy.tsum_sub (squareEnergy_summable _),squareEnergy_one] at hx
  rw [weight_energy.tsum_sub (squareEnergy_summable _),squareEnergy_two] at hy
  unfold S A
  constructor
  · linear_combination π^2 * hx
  · linear_combination π^2 * hy

end CommonPrime
