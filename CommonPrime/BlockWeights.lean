module

public import CommonPrime.Boundary
public import CommonPrime.DyadicCensus
public import CommonPrime.DivisorMoment

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset Census
open scoped Real

/-- Count a closed disk inside the lattice box of integral half-width M. -/
theorem closedCount_le_box {Q M : ℕ} (h : Q ≤ M^2) : closedCount Q ≤ (2*M+1)^2 := by
  let I := Icc (-(M:ℤ)) (M:ℤ)
  have hc (x y : ℤ) (hh : x^2+y^2 ≤ (Q:ℤ)) : x ∈ I := by
    have hm : (Q:ℤ) ≤ (M:ℤ)^2 := by exact_mod_cast h
    apply mem_Icc.mpr
    constructor
    · by_contra! h'; nlinarith only [sq_nonneg y,hh,hm,mul_pos (by linarith : 0 < -x-M) (by linarith : 0 < -x+M)]
    · by_contra! h'; nlinarith only [sq_nonneg y,hh,hm,mul_pos (by linarith : 0 < x-M) (by linarith : 0 < x+M)]
  let f (z : Disk Q) : I × I := (⟨z.val.1,hc _ _ z.property⟩,
    ⟨z.val.2,hc _ _ (by rw [add_comm]; exact z.property)⟩)
  have hinj : Function.Injective f := fun _ _ he ↦ Subtype.ext (Prod.ext
    (congrArg (fun p : I × I ↦ p.1.val) he) (congrArg (fun p : I × I ↦ p.2.val) he))
  have hi : I.card = 2*M+1 := by rw [Int.card_Icc]; omega
  calc
    _ ≤ Nat.card (I × I) := Nat.card_le_card_of_injective f hinj
    _ = _ := by simp [Nat.card_eq_fintype_card,hi,sq]

private theorem block_envelope {a n : ℕ} {K : ℝ} (hK : 1 ≤ K) (hn : n ∈ blockIndices a K) :
    n ∈ Icc 1 ⌊4*K^2⌋₊ ∧ rawWeight n ≤ (r₂ n:ℝ)*(K^2)^(-(3/4:ℝ)) := by
  obtain ⟨hl,hu,_⟩ := mem_blockIndices.mp hn
  have hk : 0 < K := by linarith
  have hnl := (pow_le_pow_left₀ hk.le hl.le 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg n))
  have hnu : (n:ℝ) ≤ 4*K^2 := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n),pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2]
  have hn' : 0 < n := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst n; simp at hl; linarith
  exact ⟨mem_Icc.mpr ⟨hn',Nat.le_floor hnu⟩,mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hk) hnl (by norm_num)) (Nat.cast_nonneg _)⟩

private theorem envelope_sq {K : ℝ} (hK : 0 < K) : ((K^2)^(-(3/4:ℝ)))^2 = (K^3)⁻¹ := by
  rw [← Real.rpow_mul_natCast (sq_nonneg K),← Real.rpow_natCast_mul hK.le]
  norm_num

/-- Diagonal in the one-block mean square, with the original r₂ weights. -/
theorem block_weight_energy (a : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∑ n ∈ blockIndices a K, rawWeight n^2 ≤ 64*(1+Real.log (4*K^2))^3/K := by
  classical
  let N := ⌊4*K^2⌋₊
  let S := Icc 1 N
  let s := blockIndices a K
  let c := (K^2)^(-(3/4:ℝ))
  have hk : 0 < K := by linarith
  have hn : (N:ℝ) ≤ 4*K^2 := Nat.floor_le (by positivity)
  have hn' : 1 ≤ N := Nat.le_floor (by norm_num; nlinarith [sq_nonneg (K-1)])
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hn')
  have hlog' := Real.log_le_log (by exact_mod_cast (show 0 < N from hn')) hn
  have hs : s ⊆ S := fun _ h ↦ (block_envelope hK h).1
  have har (n : ℕ) (h : n ∈ s) : rawWeight n^2 ≤ 16*(n.divisors.card:ℝ)^2*c^2 := by
    have hh := block_envelope hK h
    have hpos := (mem_Icc.mp hh.1).1
    have hr : (r₂ n:ℝ) ≤ 4*n.divisors.card := by exact_mod_cast r₂_le_four_divisors (Nat.ne_of_gt hpos)
    have hcmp := hh.2.trans (mul_le_mul_of_nonneg_right hr (by positivity))
    have hnon : 0 ≤ rawWeight n := by unfold rawWeight; positivity
    convert pow_le_pow_left₀ hnon hcmp 2 using 1; ring
  calc
    _ ≤ ∑ n ∈ s, 16*(n.divisors.card:ℝ)^2*c^2 := sum_le_sum har
    _ = 16*(∑ n ∈ s, (n.divisors.card:ℝ)^2)*c^2 := by simp only [mul_sum,sum_mul]
    _ ≤ 16*((N:ℝ)*(1+Real.log N)^3)*c^2 := by
      have hh := (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ ↦ sq_nonneg (i.divisors.card:ℝ))).trans (divisor_square_sum N)
      gcongr
    _ ≤ 16*((4*K^2)*(1+Real.log (4*K^2))^3)*c^2 := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hn (pow_le_pow_left₀ (by linarith) (add_le_add le_rfl hlog') 3) (by positivity) (by positivity))
        (by norm_num)) (sq_nonneg _)
    _ = _ := by dsimp only [c]; rw [envelope_sq hk]; field_simp; ring

/-- Total block weight for the part of the geometric kernel away from integers. -/
theorem block_weight_mass_sq (a : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    (∑ n ∈ blockIndices a K, rawWeight n)^2 ≤ 2401*K := by
  classical
  let N := ⌊4*K^2⌋₊
  let M := ⌈2*K⌉₊
  let s := blockIndices a K
  let c := (K^2)^(-(3/4:ℝ))
  have hk : 0 < K := by linarith
  have hu : 2*K ≤ M := Nat.le_ceil _
  have hn : (N:ℝ) ≤ 4*K^2 := Nat.floor_le (by positivity)
  have hNM : N ≤ M^2 := by
    have hh := pow_le_pow_left₀ (show 0 ≤ 2*K by positivity) hu 2
    exact_mod_cast (show (N:ℝ) ≤ (M:ℝ)^2 by nlinarith)
  have hs : s ⊆ range (N+1) := by
    intro n h; exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (block_envelope hK h).1).2)
  have hsum : (∑ n ∈ s, (r₂ n:ℝ)) ≤ (2*(M:ℝ)+1)^2 := by
    have hh : (∑ n ∈ s, r₂ n) ≤ _ := sum_le_sum_of_subset hs (f := r₂)
    rw [← closedCount_shells] at hh
    exact_mod_cast hh.trans (closedCount_le_box hNM)
  have hbox : (2*(M:ℝ)+1)^2 ≤ 49*K^2 := by
    have hm : (M:ℝ) < 2*K+1 := Nat.ceil_lt_add_one (by positivity)
    have hh := pow_le_pow_left₀ (show 0 ≤ 2*(M:ℝ)+1 by positivity) (show 2*(M:ℝ)+1 ≤ 7*K by linarith) 2
    nlinarith only [hh]
  have hsum' : (∑ n ∈ s, rawWeight n) ≤ 49*K^2*c := by
    calc
      _ ≤ ∑ n ∈ s, (r₂ n:ℝ)*c := sum_le_sum fun _ h ↦ (block_envelope hK h).2
      _ = _ := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsum.trans hbox) (by dsimp [c]; positivity)
  apply (pow_le_pow_left₀ (sum_nonneg fun n _ ↦ by unfold rawWeight; positivity) hsum' 2).trans_eq
  rw [mul_pow,envelope_sq hk]; field_simp; ring

end CommonPrime
