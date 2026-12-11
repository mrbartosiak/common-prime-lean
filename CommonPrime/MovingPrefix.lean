module

public import CommonPrime.UpperBlock

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset Census Filter
open scoped Real Topology

theorem sampled_term (a v n : ℕ) (hn : 0 < n) :
    term a n (primePhases v) =
      if ¬ IsSquare (a*n) then weight n*Real.cos (2*Real.pi*v*lambda a n-3*Real.pi/4) else 0 := by
  classical
  by_cases hs : IsSquare (a*n)
  · have hh := (parts_spec _).2.2.mpr hs
    simp [hs,term,centeredWave,hh]
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h := diskPrefix_formula a (k+1) v
    rw [sum_range_succ,← diskPrefix_formula] at h
    simp only [diskPrefix,fullValue,centeredPrefix,meanPrefix,sum_range_succ] at h
    simp only [not_false_iff,hs,↓reduceIte]
    have hz : squareTerm a (k+1) = 0 := by
      unfold squareTerm; rw [Set.indicator_of_notMem hs,zero_mul]
    rw [hz] at h
    unfold lambda; rw [← Nat.cast_mul]
    linarith

theorem prefix_interval (a v H : ℕ) : centeredPrefix a H (primePhases v) =
    ∑ n ∈ Ioc 0 H, term a n (primePhases v) := by
  induction H with
  | zero => simp [centeredPrefix]
  | succ H ih =>
    rw [centeredPrefix,sum_range_succ,← centeredPrefix,ih,sum_Ioc_succ_top (Nat.zero_le H)]

/-- Exact telescope of two clipped centered prefixes at integral radial cutoffs.
Each represented squared norm is assigned to its unique half-open block. -/
theorem upperBlock_sub_prefix (a K v : ℕ) :
    upperBlock a K v =
      centeredPrefix a (min ((2*K)^2) (movingCutoff v^2)) (primePhases v) -
        centeredPrefix a (min (K^2) (movingCutoff v^2)) (primePhases v) := by
  classical
  let L := min (K^2) (movingCutoff v^2)
  let R := min ((2*K)^2) (movingCutoff v^2)
  have hlr : L ≤ R := min_le_min_right _ (Nat.pow_le_pow_left (by omega : K ≤ 2*K) _)
  have lower (n k : ℕ) : Real.sqrt n ≤ k ↔ n ≤ k^2 := by
    rw [Real.sqrt_le_iff,and_iff_right (Nat.cast_nonneg k)]; exact_mod_cast Iff.rfl
  have he : (blockIndices a K).filter (fun n ↦ n ≤ movingCutoff v^2) =
      (Ioc L R).filter (fun n ↦ ¬ IsSquare (a*n)) := by
    ext n
    simp only [mem_filter,mem_blockIndices,mem_Ioc]
    rw [← not_le,lower,show (2:ℝ)*K = ((2*K:ℕ):ℝ) by push_cast; rfl,lower]
    dsimp [L,R]; by_cases hs : IsSquare (a*n) <;> simp [hs]; omega
  rw [upperBlock,← sum_filter,he,sum_filter,prefix_interval,prefix_interval]
  change _ = (∑ n ∈ Ioc 0 R, term a n (primePhases v)) - ∑ n ∈ Ioc 0 L, term a n (primePhases v)
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le L) hlr,sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
  rw [add_sub_cancel_left]
  apply sum_congr rfl; intro n hn
  exact (sampled_term a v n ((Nat.zero_le L).trans_lt (mem_Ioc.mp hn).1)).symm

theorem upperBand_sub_prefix (a B J v : ℕ) :
    (∑ j ∈ range J, upperBlock a ((2:ℝ)^j*B) v) =
      centeredPrefix a (min ((2^J*B)^2) (movingCutoff v^2)) (primePhases v) -
        centeredPrefix a (min (B^2) (movingCutoff v^2)) (primePhases v) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,ih,show (2:ℝ)^J*B = ((2^J*B:ℕ):ℝ) by push_cast; rfl,
      upperBlock_sub_prefix,pow_succ',mul_assoc]
    simp only [← mul_assoc]; ring_nf

/-- The coherent square terms at the two cutoffs have uniformly vanishing
difference as both cutoffs grow, directly from the actual model's mean series. -/
theorem coherent_tail_uniform {a : ℕ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, H ≤ M → |meanPrefix a M-meanPrefix a H| < ε := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp (mean_tendsto ha) (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop N] with H hH
  intro M hM
  have h := dist_triangle (meanPrefix a M) (mean a) (meanPrefix a H)
  rw [dist_comm (mean a)] at h
  change dist (meanPrefix a M) (meanPrefix a H) < ε
  linarith only [h,hN H hH,hN M (hH.trans hM)]

end CommonPrime
