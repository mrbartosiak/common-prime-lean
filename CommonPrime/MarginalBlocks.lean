module

public import CommonPrime.SourceRadicals
public import CommonPrime.PrimeRisk
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory ProbabilityTheory Finset
open scoped Topology

def sourceSet (a H : ℕ) (c : Label) := (Ioc 0 H).filter fun n ↦ radical (a*n) = c.val
def circleBlock (a H : ℕ) (c : Label) (t : Circle₁) :=
  ∑ n ∈ sourceSet a H c, weight n*wave (harmonic (a*n)) t

theorem circleBlock_continuous (a H : ℕ) (c : Label) : Continuous (circleBlock a H c) :=
  continuous_finsetSum _ fun _n _ ↦ continuous_const.mul (wave_continuous _)

private theorem harmonic_pos {n : ℕ} (hn : 0 < n) : 0 < harmonic n := by
  by_contra! h
  have he := (parts_spec n).1
  simp [Nat.eq_zero_of_le_zero h] at he
  omega

private theorem abs_wave_le (k : ℕ) (t : Circle₁) : |wave k t| ≤ 1 := by
  induction t using QuotientAddGroup.induction_on with
  | _ x => rw [wave_coe]; exact Real.abs_cos_le_one _

theorem prime_circleBlock_sup : ∃ C : ℝ, 0 ≤ C ∧ ∀ a q H : ℕ, ∀ (ha : 0<a)
    (hq : q.Prime) (hqa : a < q) (t : Circle₁),
    |circleBlock a H (label (a*q) (fresh_prime_radical ha hq hqa)) t| ≤ C*(q:ℝ)^(-(23/32:ℝ)) := by
  obtain ⟨C,hC,h⟩ := prime_block_mass
  refine ⟨C,hC,?_⟩
  intro a q H ha hq hqa t
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (h a q H ha hq)
  apply sum_le_sum
  intro n _
  rw [abs_mul,abs_of_nonneg (weight_nonneg _)]
  exact mul_le_of_le_one_right (weight_nonneg _) (abs_wave_le ..)

theorem circleBlock_mean {a : ℕ} (ha : 0 < a) (H : ℕ) (c : Label) :
    ∫ t, circleBlock a H c t ∂haar₁ = 0 := by
  unfold circleBlock
  rw [integral_finsetSum]
  · apply sum_eq_zero
    intro n hn
    rw [integral_const_mul,wave_mean (harmonic_pos (Nat.mul_pos ha (mem_Ioc.mp (mem_filter.mp hn).1).1)),mul_zero]
  · intro n _
    exact (continuous_const.mul (wave_continuous _)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- First harmonic lower bound for the centered complete block at finite H.
All other harmonics remain present in the second moment. -/
theorem prime_circleBlock_second {a q H : ℕ} (ha : 0<a) (hq : q.Prime) (hqa : a < q)
    (hqH : q ≤ H) : weight q^2/2 ≤
    ∫ t, (circleBlock a H (label (a*q) (fresh_prime_radical ha hq hqa)) t)^2 ∂haar₁ := by
  let c := label (a*q) (fresh_prime_radical ha hq hqa)
  let S := sourceSet a H c
  let f (n : ℕ) (t : Circle₁) := weight n*wave (harmonic (a*n)) t
  have cont (n : ℕ) : Continuous (f n) := continuous_const.mul (wave_continuous _)
  have cq : q ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq.pos,hqH⟩,rfl⟩
  have hp (n : ℕ) (hn : n ∈ S) : 0 < harmonic (a*n) :=
    harmonic_pos (Nat.mul_pos ha (mem_Ioc.mp (mem_filter.mp hn).1).1)
  have pair (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ S) :
      ∫ t, f m t*f n t ∂haar₁ =
        (weight m*weight n)*(if harmonic (a*m) = harmonic (a*n) then 1/2 else 0) := by
    have eq t : f m t*f n t = (weight m*weight n)*(wave (harmonic (a*m)) t*wave (harmonic (a*n)) t) := by
      dsimp [f]; ring
    simp_rw [eq]
    rw [integral_const_mul,wave_pair (hp m hm) (hp n hn)]
  have nonneg (m : ℕ) (hm : m ∈ S) (n : ℕ) (hn : n ∈ S) :
      0 ≤ ∫ t, f m t*f n t ∂haar₁ := by
    rw [pair m hm n hn]
    exact mul_nonneg (mul_nonneg (weight_nonneg _) (weight_nonneg _)) (by split_ifs <;> norm_num)
  have eq t : (circleBlock a H c t)^2 = ∑ m ∈ S, ∑ n ∈ S, f m t*f n t := by
    change (∑ n ∈ S, f n t)^2 = _
    simp only [sq,sum_mul,mul_sum]
    exact sum_comm
  have intg (m n : ℕ) : Integrable (fun t ↦ f m t*f n t) haar₁ :=
    ((cont m).mul (cont n)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change _ ≤ ∫ t, (circleBlock a H c t)^2 ∂haar₁
  simp_rw [eq]
  rw [integral_finsetSum S (fun m _ ↦ integrable_finsetSum _ fun n _ ↦ intg m n)]
  simp_rw [fun m ↦ integral_finsetSum S (fun n (_ : n ∈ S) ↦ intg m n)]
  calc
    _ = ∫ t, f q t*f q t ∂haar₁ := by rw [pair q cq q cq]; simp; ring
    _ ≤ ∑ n ∈ S, ∫ t, f q t*f n t ∂haar₁ := single_le_sum (nonneg q cq) cq
    _ ≤ _ := single_le_sum (fun m hm ↦ sum_nonneg (nonneg m hm)) cq

def normLabels (a H : ℕ) : Finset Label :=
  (Ioc 0 H).biUnion fun n ↦ if h : 1 < radical (a*n) then {label (a*n) h} else ∅

theorem normLabel_mem {a H n : ℕ} (hn : n ∈ Ioc 0 H) (h : 1 < radical (a*n)) :
    label (a*n) h ∈ normLabels a H := mem_biUnion.mpr ⟨n,hn,by simp [h]⟩

theorem fullValue_blocks (a H : ℕ) (u : Phases) :
    fullValue a H u = meanPrefix a H +
      ∑ c ∈ normLabels a H, circleBlock a H c (u c) := by
  unfold fullValue
  congr 1
  have pref : centeredPrefix a H u = ∑ n ∈ Ioc 0 H, term a n u := by
    induction H with
    | zero => simp [centeredPrefix]
    | succ H ih => rw [centeredPrefix,sum_range_succ,← centeredPrefix,ih,sum_Ioc_succ_top (Nat.zero_le H)]
  rw [pref]
  simp only [circleBlock,sourceSet,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n hn
  by_cases h : 1 < radical (a*n)
  · rw [sum_eq_single_of_mem (label (a*n) h) (normLabel_mem hn h)]
    · simp [term,centeredWave,h,label]
    · intro c _ hne
      have ne : radical (a*n) ≠ c.val := fun e ↦ hne (Subtype.ext e.symm)
      simp [ne]
  · have ne (c : Label) : radical (a*n) ≠ c.val := fun e ↦ h (e ▸ c.property.1)
    simp [term,centeredWave,h,ne]

end CommonPrime
