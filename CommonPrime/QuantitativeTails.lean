module

public import CommonPrime.Model

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Filter Finset MeasureTheory
open scoped Topology

/-- A fixed power margin in the disk coefficients suffices at the
rectangle cutoff. The constant is absolute. -/
theorem weight_bound_joint : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    weight n ≤ C*(n:ℝ)^(-(23/32:ℝ)) := by
  obtain ⟨K,hK⟩ := r₂_all_power_bounds 64 (by decide)
  let c := (K : ℝ)^(1/64 : ℝ)
  refine ⟨c/π, by dsimp [c]; positivity, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [weight,Real.zero_rpow]
  have h : (r₂ n : ℝ)^64 ≤ (K : ℝ)*(n : ℝ)^2 := by exact_mod_cast hK n hn.ne'
  have hb := Real.rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ 1/64 by norm_num)
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    ← Real.rpow_natCast_mul (by positivity)] at hb
  norm_num at hb
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  calc
    weight n ≤ (c*(n : ℝ)^(1/32:ℝ))*(n : ℝ)^(-(3/4:ℝ))/π :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by positivity)) Real.pi_pos.le
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hn']; norm_num; ring

/-- Summing with a positive power of the original norm gives a uniform
tail estimate by taking its minimum on each tail. -/
theorem weighted_energy_joint : Summable (fun n : ℕ ↦ (n:ℝ)^(3/8:ℝ)*weight n^2) := by
  obtain ⟨C,hC,h⟩ := weight_bound_joint
  apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _
    ((Real.summable_nat_rpow.mpr (by norm_num : -(17/16:ℝ) < -1)).mul_left (C^2))
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [Real.zero_rpow]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ (n:ℝ)^(3/8:ℝ)*(C*(n:ℝ)^(-(23/32:ℝ)))^2 := by
      gcongr; exacts [weight_nonneg _,h n]
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast hp.le,mul_left_comm,← Real.rpow_add hp]
      norm_num

theorem weighted_coherent_joint (a : ℕ) (ha : 0 < a) :
    Summable (fun n : ℕ ↦ (n:ℝ)^(3/16:ℝ)*|squareTerm a n|) := by
  obtain ⟨C,hC,h⟩ := weight_bound_joint
  let k (n : {n : ℕ // IsSquare (a*n)}) := harmonic (a*n.val)
  have he (n : {n : ℕ // IsSquare (a*n)}) : k n ^ 2 = a*n.val := by
    simpa [k, (parts_spec (a*n.val)).2.2.mpr n.property] using (parts_spec (a*n.val)).1
  have hi : Function.Injective k := by
    intro m n e
    apply Subtype.ext; apply Nat.eq_of_mul_eq_mul_left ha
    rw [← he m, ← he n, e]
  have sub : Summable (fun n : {n : ℕ // IsSquare (a*n)} ↦ (n.val:ℝ)^(3/16:ℝ)*weight n.val) := by
    apply Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (weight_nonneg _)) _
      (((Real.summable_nat_rpow.mpr (by norm_num : -(17/16:ℝ) < -1)).comp_injective hi).mul_left
        (C*(a:ℝ)^(17/32:ℝ)))
    intro n
    by_cases hz : n.val = 0
    · simp [hz,Real.zero_rpow]; positivity
    have hn' : 0 < (n.val:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
    have hk : (k n : ℝ)^2 = (a:ℝ)*(n.val:ℝ) := by exact_mod_cast he n
    have hc := congrArg (fun x : ℝ ↦ x^(-(17/32:ℝ))) hk
    simp only [← Real.rpow_natCast_mul (by positivity : 0 ≤ (k n:ℝ)),Nat.cast_ofNat,
      Real.mul_rpow ha'.le hn'.le] at hc
    change (n.val:ℝ)^_ * weight n.val ≤ C*_ * (k n:ℝ)^_
    calc
      _ ≤ (n.val:ℝ)^(3/16:ℝ)*(C*(n.val:ℝ)^(-(23/32:ℝ))) :=
        mul_le_mul_of_nonneg_left (h _) (by positivity)
      _ = C*(n.val:ℝ)^(-(17/32:ℝ)) := by rw [mul_left_comm,← Real.rpow_add hn']; norm_num
      _ = _ := by
        rw [← show (2:ℝ)* -(17/32:ℝ) = -(17/16:ℝ) by norm_num,hc]
        rw [mul_assoc,← mul_assoc ((a:ℝ)^_),← Real.rpow_add ha']
        norm_num
  have hind : Summable ({n : ℕ | IsSquare (a*n)}.indicator (fun n ↦ (n:ℝ)^(3/16:ℝ)*weight n)) :=
    summable_subtype_iff_indicator.mp sub
  apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ hind
  intro n
  by_cases hn : IsSquare (a*n)
  · have hm : n ∈ {m : ℕ | IsSquare (a*m)} := hn
    simp only [squareTerm,Set.indicator_of_mem hm,abs_mul,abs_of_nonneg (weight_nonneg _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_of_le_one_right (weight_nonneg _) (Real.abs_cos_le_one _)
  · have hm : n ∉ {m : ℕ | IsSquare (a*m)} := hn
    simp [squareTerm,Set.indicator_of_notMem hm]

private theorem weighted_interval {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {e : ℝ} (he : 0 ≤ e)
    (hs : Summable (fun n : ℕ ↦ (n:ℝ)^e*f n)) {H M : ℕ} (hH : 0 < H) :
    ∑ n ∈ Ioc H M, f n ≤ (∑' n : ℕ, (n:ℝ)^e*f n) / (H:ℝ)^e := by
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by exact_mod_cast hH) e)).mpr
  rw [mul_comm,Finset.mul_sum]
  exact (sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (Nat.cast_nonneg H) (by exact_mod_cast (mem_Ioc.mp hn).1.le) he) (hf n)).trans
    (hs.sum_le_tsum _ (fun n _ ↦ mul_nonneg (by positivity) (hf n)))

/-- Uniform in both original-norm cutoffs, including a moving upper endpoint. -/
theorem disk_coefficient_tails (a : ℕ) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ H M : ℕ, 0 < H →
      (∑ n ∈ Ioc H M, weight n^2) ≤ C/(H:ℝ)^(3/8:ℝ) ∧
      (∑ n ∈ Ioc H M, |squareTerm a n|) ≤ C/(H:ℝ)^(3/16:ℝ) := by
  let E := ∑' n : ℕ, (n:ℝ)^(3/8:ℝ)*weight n^2
  let D := ∑' n : ℕ, (n:ℝ)^(3/16:ℝ)*|squareTerm a n|
  refine ⟨max E D,(show 0 ≤ E from tsum_nonneg fun n ↦ by positivity).trans (le_max_left ..),?_⟩
  intro H M hH
  constructor
  · exact (weighted_interval (fun n ↦ sq_nonneg (weight n)) (by norm_num) weighted_energy_joint hH).trans
      (div_le_div_of_nonneg_right (le_max_left E D) (by positivity))
  · exact (weighted_interval (fun n ↦ abs_nonneg (squareTerm a n)) (by norm_num) (weighted_coherent_joint a ha) hH).trans
      (div_le_div_of_nonneg_right (le_max_right E D) (by positivity))

end CommonPrime
