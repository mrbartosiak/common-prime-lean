module

public import CommonPrime.TaperBlock
public import CommonPrime.SmallSplit

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset Census Filter PrimeSum
open scoped Topology

def taperCentered (c : ℕ → ℝ) (a H p : ℕ) := ∑ n ∈ Ioc 0 H, c n*term a n (primePhases p)

theorem taperBlock_sub_prefix (c : ℕ → ℝ) (a K p : ℕ) :
    taperBlock c a K p =
      taperCentered c a (min ((2*K)^2) (movingCutoff p^2)) p -
      taperCentered c a (min (K^2) (movingCutoff p^2)) p := by
  classical
  let L := min (K^2) (movingCutoff p^2)
  let R := min ((2*K)^2) (movingCutoff p^2)
  have hlr : L ≤ R := min_le_min_right _ (Nat.pow_le_pow_left (by omega : K ≤ 2*K) _)
  have lower (n k : ℕ) : Real.sqrt n ≤ k ↔ n ≤ k^2 := by
    rw [Real.sqrt_le_iff,and_iff_right (Nat.cast_nonneg k)]; exact_mod_cast Iff.rfl
  have he : (blockIndices a K).filter (fun n ↦ n ≤ movingCutoff p^2) =
      (Ioc L R).filter (fun n ↦ ¬ IsSquare (a*n)) := by
    ext n; simp only [mem_filter,mem_blockIndices,mem_Ioc]
    rw [← not_le,lower,show (2:ℝ)*K = ((2*K:ℕ):ℝ) by push_cast; rfl,lower]
    dsimp [L,R]; by_cases hs : IsSquare (a*n) <;> simp [hs]; omega
  rw [taperBlock,← sum_filter,he,sum_filter,taperCentered,taperCentered]
  change _ = (∑ n ∈ Ioc 0 R, c n*term a n (primePhases p)) - ∑ n ∈ Ioc 0 L, c n*term a n (primePhases p)
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le L) hlr,sum_union (Ioc_disjoint_Ioc_of_le le_rfl),add_sub_cancel_left]
  apply sum_congr rfl; intro n hn
  rw [sampled_term a p n ((Nat.zero_le L).trans_lt (mem_Ioc.mp hn).1)]
  split_ifs <;> ring

private theorem taperBand_sub (c : ℕ → ℝ) (a B J p : ℕ) :
    (∑ j ∈ range J, taperBlock c a ((2:ℝ)^j*B) p) =
      taperCentered c a (min ((2^J*B)^2) (movingCutoff p^2)) p -
      taperCentered c a (min (B^2) (movingCutoff p^2)) p := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,ih,show (2:ℝ)^J*B = ((2^J*B:ℕ):ℝ) by push_cast; rfl,
      taperBlock_sub_prefix,pow_succ',mul_assoc]
    simp only [← mul_assoc]; ring_nf

theorem taperCentered_upper (a : ℕ) (ha : 0<a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ c : ℕ → ℝ, (∀ n, |c n| ≤ 1) →
    dyadicSquare Z (fun p ↦ Real.pi*(taperCentered c a (movingCutoff p^2) p-
      taperCentered c a (smallRadius Z^2) p)) ≤ C/base Z := by
  obtain ⟨C,hC,h⟩ := smallMajorant_blocks a ha
  refine ⟨C,hC,?_⟩
  filter_upwards [h,smallRadius_bounds] with Z hZ hb
  intro c hc
  let B := smallRadius Z
  let M := movingCutoff (2*Z)
  have hm : B ≤ M := hb.2.2.trans (movingCutoff_mono (by omega))
  have top : M < 2^(smallLevels Z)*B :=
    (Nat.div_lt_iff_lt_mul hb.1).mp (Nat.lt_pow_succ_log_self (by decide : 1<2) (M/B))
  have hh := hZ (fun K p ↦ Real.pi*taperBlock c a K p) (fun K _ ↦ taperBlock_gram c hc a Z K)
  apply le_trans (le_of_eq _) hh
  unfold dyadicSquare; congr 1; apply sum_congr rfl; intro p hp
  obtain ⟨hlo,hhi⟩ := mem_Ioc.mp (mem_dyadicPrimes3.mp hp).1
  dsimp only
  rw [← mul_sum,taperBand_sub,min_eq_right (Nat.pow_le_pow_left ((movingCutoff_mono hhi).trans top.le) 2),
    min_eq_left (Nat.pow_le_pow_left (hb.2.2.trans (movingCutoff_mono hlo.le)) 2)]

end CommonPrime
