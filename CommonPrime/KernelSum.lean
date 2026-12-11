module

public import CommonPrime.DyadicCensus
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset
open scoped Real

/-- Each shell (r/2,r] contributes at most 2C when the mass up to r is ≤ C r. -/
theorem dyadic_kernel_sum {ι : Type*} (s : Finset ι) (w d g : ι → ℝ) (Z : ℕ) {C : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hg : ∀ i ∈ s, g i ≤ Z)
    (hgd : ∀ i ∈ s, g i * d i ≤ 1) (hC : 0 ≤ C)
    (hcount : ∀ r : ℝ, 0 < r → r ≤ 1/4 →
      ∑ i ∈ s with d i ≤ r, w i ≤ C*r) :
    ∑ i ∈ s, w i*g i ≤ (2*(Nat.log 2 Z : ℝ)+3)*C + 4*∑ i ∈ s, w i := by
  classical
  let near := fun r : ℝ ↦ s.filter (fun i ↦ d i ≤ r)
  have shell (k : ℕ) (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4) :
      ∑ i ∈ near r, w i*g i ≤ C*((Z:ℝ)*r/2^k+2*k) := by
    induction k generalizing r with
    | zero =>
      calc
        _ ≤ ∑ i ∈ near r, w i*(Z:ℝ) := sum_le_sum (fun i hi ↦
          mul_le_mul_of_nonneg_left (hg _ (mem_filter.mp hi).1) (hw _ (mem_filter.mp hi).1))
        _ ≤ C*r*Z := by rw [← sum_mul]; gcongr; exact hcount r hr hr'
        _ = _ := by push_cast; ring
    | succ k ih =>
      have hr₂ : 0 < r/2 := by positivity
      have sub : near (r/2) ⊆ near r := fun i hi ↦ mem_filter.mpr
        ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans (by linarith)⟩
      have hfar (i : ι) (hi : i ∈ near r \ near (r/2)) : g i ≤ 2/r := by
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
        have hmem := (mem_filter.mp h₁).1
        have hd : r/2 < d i := lt_of_not_ge (fun h ↦ h₂ (mem_filter.mpr ⟨hmem,h⟩))
        calc
          _ ≤ 1/d i := (le_div_iff₀ (hr₂.trans hd)).mpr (hgd i hmem)
          _ ≤ 2/r := (div_le_div_iff₀ (hr₂.trans hd) hr).mpr (by linarith)
      have hmass : ∑ i ∈ near r \ near (r/2), w i ≤ C*r :=
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ ↦ hw _ (mem_filter.mp hi).1)).trans
          (hcount _ hr hr')
      have hband : ∑ i ∈ near r \ near (r/2), w i*g i ≤ 2*C := by
        calc
          _ ≤ ∑ i ∈ near r \ near (r/2), w i*(2/r) := sum_le_sum (fun i hi ↦
            mul_le_mul_of_nonneg_left (hfar i hi) (hw _ (mem_filter.mp (mem_sdiff.mp hi).1).1))
          _ ≤ (C*r)*(2/r) := by rw [← sum_mul]; gcongr
          _ = _ := by field_simp
      rw [← sum_sdiff sub]
      apply (add_le_add hband (ih (r/2) hr₂ (by linarith))).trans
      push_cast; rw [pow_succ]; ring_nf; rfl
  let k := Nat.log 2 Z+1
  have hlarge : (Z:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) Z).le
  have hnear := shell k (1/4) (by norm_num) le_rfl
  have hbudget : (Z:ℝ)*(1/4)/2^k ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hfar (i : ι) (hi : i ∈ s \ near (1/4)) : g i ≤ 4 := by
    obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
    have hh : 1/4 < d i := lt_of_not_ge (fun h ↦ hout (mem_filter.mpr ⟨hi,h⟩))
    by_contra! h
    nlinarith only [hgd i hi,mul_pos (by linarith : 0 < g i-4) (by linarith : 0 < d i),hh]
  have hs : near (1/4) ⊆ s := filter_subset _ _
  rw [← sum_sdiff hs (f := fun i ↦ w i*g i)]
  calc
    _ ≤ (∑ i ∈ s \ near (1/4), w i*4) + C*((Z:ℝ)*(1/4)/2^k+2*k) :=
      add_le_add (sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hfar i hi) (hw _ (mem_sdiff.mp hi).1))) hnear
    _ ≤ (∑ i ∈ s, w i)*4 + C*(1+2*k) := by
      rw [← sum_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i hi _ ↦ hw i hi)) (by norm_num))
        (mul_le_mul_of_nonneg_left (add_le_add hbudget le_rfl) hC)
    _ = _ := by dsimp [k]; push_cast; ring

end CommonPrime
