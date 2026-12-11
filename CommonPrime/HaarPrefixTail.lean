module

public import CommonPrime.QuantitativeTails
public import CommonPrime.PrimeRisk

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Filter Finset
open scoped Topology

private theorem prefix_difference {E : Type*} [AddCommGroup E] (f : ℕ → E)
    {H M : ℕ} (h : H ≤ M) :
    (∑ i ∈ range M, f (i+1)) - (∑ i ∈ range H, f (i+1)) = ∑ n ∈ Ioc H M, f n := by
  induction M, h using Nat.le_induction with
  | base => simp
  | succ M h ih => rw [sum_range_succ,sum_Ioc_succ_top h,← ih]; abel

theorem meanPrefix_sub_bound (a H M : ℕ) (h : H ≤ M) :
    |meanPrefix a M - meanPrefix a H| ≤ ∑ n ∈ Ioc H M, |squareTerm a n| := by
  unfold meanPrefix
  rw [prefix_difference _ h]
  exact abs_sum_le_sum_abs .. 

private theorem prefixL_sub_sq (a H M : ℕ) (ha : 0 < a) (h : H ≤ M) :
    ‖prefixL a M - prefixL a H‖^2 ≤ ∑ n ∈ Ioc H M, weight n^2 := by
  unfold prefixL
  rw [prefix_difference _ h,← real_inner_self_eq_norm_sq,inner_sum]
  apply sum_le_sum
  intro n hn
  have hn' : 0 < n := (Nat.zero_le H).trans_lt (mem_Ioc.mp hn).1
  rw [sum_inner,sum_eq_single_of_mem n hn]
  · rw [inner_mode ha hn' hn']
    split_ifs <;> nlinarith [sq_nonneg (weight n)]
  · intro j hj hne
    simp [inner_mode ha ((Nat.zero_le H).trans_lt (mem_Ioc.mp hj).1) hn',hne]

theorem coherent_bound_sq {B : ℝ} {H : ℕ} (_hH : 0 < H) :
    (B/(H:ℝ)^(3/16:ℝ))^2 = B^2/(H:ℝ)^(3/8:ℝ) := by
  rw [div_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg H)]
  norm_num

/-- Mean square for the full reading minus the original-norm prefix, with
the constant term summed coherently before squaring. -/
theorem haar_prefix_tail (a : ℕ) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 0 < H →
    (∫ u, (W a u - fullValue a H u)^2 ∂phaseLaw) ≤ C/(H:ℝ)^(3/8:ℝ) := by
  obtain ⟨B,hB,h⟩ := disk_coefficient_tails a ha
  refine ⟨2*(B^2+B),by positivity,?_⟩
  intro H hH
  have mu : |mean a - meanPrefix a H| ≤ B/(H:ℝ)^(3/16:ℝ) := by
    apply le_of_tendsto ((mean_tendsto ha).sub_const _).abs
    filter_upwards [eventually_ge_atTop H] with M hm
    exact (meanPrefix_sub_bound a H M hm).trans (h H M hH).2
  have en : ‖centered a-prefixL a H‖^2 ≤ B/(H:ℝ)^(3/8:ℝ) := by
    apply le_of_tendsto (((centered_tendsto ha).sub_const _).norm.pow 2)
    filter_upwards [eventually_ge_atTop H] with M hm
    exact (prefixL_sub_sq a H M ha hm).trans (h H M hH).1
  let d := mean a-meanPrefix a H
  let z := centered a-prefixL a H
  have h1 := (1 : C(Phases,ℝ)).coeFn_toLp (p := 2) (𝕜 := ℝ) phaseLaw
  have norm1 : ‖oneL‖ = 1 := by
    have hh : ‖oneL‖^2 = 1 := by
      rw [norm_sq_model]
      calc
        _ = ∫ _ : Phases, (1:ℝ) ∂phaseLaw := by
          apply integral_congr_ae
          filter_upwards [h1] with u hu
          change oneL u = 1 at hu
          simp [hu]
        _ = _ := by simp
    nlinarith [norm_nonneg oneL]
  have idn : (∫ u, (W a u - fullValue a H u)^2 ∂phaseLaw) = ‖d • oneL+z‖^2 := by
    rw [norm_sq_model]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (d • oneL) z,Lp.coeFn_smul d oneL,
      Lp.coeFn_sub (centered a) (prefixL a H),prefix_ae a H,h1] with u hu hd hz hp hu1
    change oneL u = 1 at hu1
    change z u = centered a u-prefixL a H u at hz
    simp only [W,fullValue,hu,Pi.add_apply,hd,Pi.smul_apply,smul_eq_mul,hu1,mul_one,hz,hp,d]
    ring
  rw [idn]
  have ht := norm_add_le (d • oneL) z
  rw [norm_smul,Real.norm_eq_abs,norm1,mul_one] at ht
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hd := pow_le_pow_left₀ (abs_nonneg _) mu 2
  rw [coherent_bound_sq hH] at hd
  change |d|^2 ≤ _ at hd
  change ‖z‖^2 ≤ _ at en
  calc
    _ ≤ 2*(|d|^2+‖z‖^2) := by nlinarith only [hsq,sq_nonneg (|d|-‖z‖)]
    _ ≤ 2*(B^2/(H:ℝ)^(3/8:ℝ)+B/(H:ℝ)^(3/8:ℝ)) := by gcongr
    _ = _ := by ring

end CommonPrime
