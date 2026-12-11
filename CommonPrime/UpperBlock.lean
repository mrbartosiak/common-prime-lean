module

public import CommonPrime.Geometric
public import CommonPrime.KernelSum

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset Census
open scoped Real

/-- The irrational portion of the Fourier block with the paper's moving cutoff. -/
def upperBlock (a : ℕ) (K : ℝ) (v : ℕ) : ℝ := ∑ n ∈ blockIndices a K,
  if n ≤ movingCutoff v^2 then weight n * Real.cos (2*Real.pi*v*lambda a n-3*Real.pi/4) else 0

def clippedAtom (a n v : ℕ) : ℂ :=
  if n ≤ movingCutoff v^2 then (rawWeight n:ℂ)*osc (v*lambda a n) else 0

private theorem raw_nonneg (n : ℕ) : 0 ≤ rawWeight n := by unfold rawWeight; positivity

private theorem block_le_complex (a : ℕ) (K : ℝ) (v : ℕ) :
    (Real.pi*upperBlock a K v)^2 ≤ ‖∑ n ∈ blockIndices a K, clippedAtom a n v‖^2 := by
  let z := Complex.exp (((-(3*Real.pi/4):ℝ):ℂ)*Complex.I)
  have hz : ‖z‖ = 1 := by simp [z,Complex.norm_exp]
  have h (x : ℝ) : (z*osc x).re = Real.cos (2*Real.pi*x-3*Real.pi/4) := by
    unfold osc; dsimp only [z]; rw [← Complex.exp_add,← Complex.exp_ofReal_mul_I_re]
    congr 2; push_cast; ring
  have he : Real.pi*upperBlock a K v = (z*∑ n ∈ blockIndices a K, clippedAtom a n v).re := by
    rw [upperBlock,mul_sum,mul_sum,Complex.re_sum]
    apply sum_congr rfl; intro n _
    unfold clippedAtom
    by_cases hn : n ≤ movingCutoff v^2
    · simp only [hn,↓reduceIte]
      rw [mul_left_comm z,Complex.re_ofReal_mul,h]
      unfold weight rawWeight
      rw [show 2*Real.pi*((v:ℝ)*lambda a n) = 2*Real.pi*v*lambda a n by ring]
      field_simp
    · simp [hn]
  rw [he]
  have hh := Complex.sq_norm_sub_sq_re (z*∑ n ∈ blockIndices a K, clippedAtom a n v)
  rw [norm_mul,hz,one_mul] at hh
  linarith [sq_nonneg (z*∑ n ∈ blockIndices a K, clippedAtom a n v).im]

private theorem atom_pair (a m n v : ℕ) :
    clippedAtom a m v * star (clippedAtom a n v) =
    if m ≤ movingCutoff v^2 ∧ n ≤ movingCutoff v^2 then
      ((rawWeight m*rawWeight n:ℝ):ℂ)*osc (v*(lambda a m-lambda a n)) else 0 := by
  by_cases hm : m ≤ movingCutoff v^2 <;> by_cases hn : n ≤ movingCutoff v^2
  all_goals simp only [clippedAtom,hm,hn,true_and,false_and,↓reduceIte,star_zero,mul_zero,zero_mul]
  rw [star_mul,← osc_neg,Complex.star_def,Complex.conj_ofReal,Complex.ofReal_mul,mul_sub,sub_eq_add_neg,osc_add]
  ring

theorem gram_entry (a m n Z : ℕ) :
    ∑ v ∈ Ioc Z (2*Z), clippedAtom a m v * star (clippedAtom a n v) =
    ((rawWeight m*rawWeight n:ℝ):ℂ) * ∑ v ∈ clip m n Z, osc (v*(lambda a m-lambda a n)) := by
  simp_rw [atom_pair]; rw [clip,mul_sum,sum_filter]

def blockMajorant (a Z : ℕ) (K : ℝ) :=
  ∑ p ∈ (blockIndices a K) ×ˢ (blockIndices a K),
    (rawWeight p.1*rawWeight p.2)*clippedKernel p.1 p.2 Z (lambda a p.1-lambda a p.2)

/-- Difference-frequency majorant for the real cosine second moment. Each diagonal
term is estimated once. Off the diagonal the original weights survive the expansion. -/
theorem upperBlock_gram (a Z : ℕ) (K : ℝ) :
    ∑ v ∈ Ioc Z (2*Z), (Real.pi*upperBlock a K v)^2 ≤
      ∑ p ∈ (blockIndices a K) ×ˢ (blockIndices a K),
        (rawWeight p.1*rawWeight p.2)*clippedKernel p.1 p.2 Z (lambda a p.1-lambda a p.2) := by
  classical
  let s := blockIndices a K
  let V := Ioc Z (2*Z)
  let A := fun v ↦ ∑ n ∈ s, clippedAtom a n v
  have he : (∑ v ∈ V, ((‖A v‖^2:ℝ):ℂ)) =
      ∑ p ∈ s ×ˢ s, ∑ v ∈ V, clippedAtom a p.1 v * star (clippedAtom a p.2 v) := by
    rw [sum_comm]
    apply sum_congr rfl; intro v _
    rw [Complex.ofReal_pow,← Complex.mul_conj']
    change (∑ m ∈ s, clippedAtom a m v)*((starRingEnd ℂ) (∑ n ∈ s, clippedAtom a n v)) = _
    rw [map_sum,sum_mul,sum_product]
    apply sum_congr rfl; intro m _; rw [mul_sum]; rfl
  calc
    _ ≤ ∑ v ∈ V, ‖A v‖^2 := sum_le_sum (fun v _ ↦ block_le_complex a K v)
    _ = ‖∑ v ∈ V, ((‖A v‖^2:ℝ):ℂ)‖ := by
      rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ ↦ sq_nonneg _))]
    _ ≤ ∑ p ∈ s ×ˢ s, ‖∑ v ∈ V, clippedAtom a p.1 v * star (clippedAtom a p.2 v)‖ := he ▸ norm_sum_le _ _
    _ = _ := by
      apply sum_congr rfl; intro p _
      rw [show V = Ioc Z (2*Z) from rfl,gram_entry,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (raw_nonneg _) (raw_nonneg _))]
      rfl

/-- One moving block. The diagonal energy and total coefficient mass stay visible
for applications with different arithmetic estimates. -/
theorem blockMajorant_census_bound (a : ℕ) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : ℕ) (K : ℝ), 1 ≤ K →
      let s := blockIndices a K
      blockMajorant a Z K ≤
        (Z:ℝ)*(∑ n ∈ s, rawWeight n^2) +
        (2*(Nat.log 2 Z : ℝ)+3)*(C*K^(1+η)) + 4*(∑ n ∈ s, rawWeight n)^2 := by
  classical
  obtain ⟨C,hC,h⟩ := weighted_census a ha hη
  refine ⟨C,hC,?_⟩; intro Z K hK
  let s := blockIndices a K
  let P := s ×ˢ s
  let off := P.filter (fun p ↦ p.1 ≠ p.2)
  let freq := fun p : ℕ × ℕ ↦ lambda a p.1-lambda a p.2
  let w := fun p : ℕ × ℕ ↦ rawWeight p.1*rawWeight p.2
  let g := fun p : ℕ × ℕ ↦ clippedKernel p.1 p.2 Z (freq p)
  have hw (p : ℕ × ℕ) : 0 ≤ w p := mul_nonneg (raw_nonneg _) (raw_nonneg _)
  have hc (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/4) :
      ∑ p ∈ off with integerDistance (freq p) ≤ r, w p ≤ C*K^(1+η)*r := by
    have hs : off.filter (fun p ↦ integerDistance (freq p) ≤ r) ⊆ diffPairs a K r := by
      intro p hp; obtain ⟨hh,ht⟩ := mem_filter.mp hp
      obtain ⟨hp',hn⟩ := mem_filter.mp hh
      exact mem_filter.mpr ⟨hp',hn,round (freq p),ht⟩
    have hn : 0 ≤ ∑ p ∈ sumPairs a K r, w p := sum_nonneg (fun p _ ↦ hw p)
    exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ ↦ hw p)).trans
      ((le_add_of_nonneg_right hn).trans (h K r hK hr hr'))
  have ho := dyadic_kernel_sum off w (fun p ↦ integerDistance (freq p)) g Z
    (fun p _ ↦ hw p) (fun p _ ↦ (clippedKernel_bounds _ _ _ _).2.1)
    (fun p _ ↦ ((clippedKernel_bounds _ _ _ _).2.2).trans (by norm_num)) (by positivity) hc
  have hmass : ∑ p ∈ off, w p ≤ (∑ n ∈ s, rawWeight n)^2 := by
    apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ P) (fun p _ _ ↦ hw p)).trans_eq
    simp only [P,w,sum_product,sq,sum_mul,mul_sum]
    exact sum_comm
  have hd : P.filter (fun p ↦ ¬ p.1 ≠ p.2) = s.diag := by
    ext p; simp [P,Finset.mem_diag]; aesop
  have hdiag : ∑ p ∈ s.diag, w p*g p ≤ (Z:ℝ)*∑ n ∈ s, rawWeight n^2 := by
    rw [sum_diag,mul_sum]; apply sum_le_sum; intro n _
    calc
      _ ≤ w (n,n)*Z := mul_le_mul_of_nonneg_left (clippedKernel_bounds _ _ _ _).2.1 (hw _)
      _ = _ := by dsimp [w]; ring
  have hsplit := sum_filter_add_sum_filter_not P (fun p ↦ p.1 ≠ p.2) (fun p ↦ w p*g p)
  rw [hd] at hsplit
  change (∑ p ∈ P, w p*g p) ≤ _
  rw [← hsplit]
  change (∑ p ∈ off, w p*g p) + (∑ p ∈ s.diag, w p*g p) ≤ _
  linarith only [ho,hdiag,hmass]

theorem upperBlock_census_bound (a : ℕ) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Z : ℕ) (K : ℝ), 1 ≤ K →
      let s := blockIndices a K
      ∑ v ∈ Ioc Z (2*Z), (Real.pi*upperBlock a K v)^2 ≤
        (Z:ℝ)*(∑ n ∈ s, rawWeight n^2) +
        (2*(Nat.log 2 Z : ℝ)+3)*(C*K^(1+η)) + 4*(∑ n ∈ s, rawWeight n)^2 := by
  obtain ⟨C,hC,h⟩ := blockMajorant_census_bound a ha hη
  exact ⟨C,hC,fun Z K hK ↦ (upperBlock_gram a Z K).trans (h Z K hK)⟩

end CommonPrime
