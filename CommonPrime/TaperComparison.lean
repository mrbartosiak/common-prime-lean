module

public import CommonPrime.SpectralApproximation
public import CommonPrime.TaperTail
public import CommonPrime.DiskWindow

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Filter Finset Census PrimeSum
open scoped Topology

private theorem diskTerm_split (a p n : ℕ) (hn : 0<n) :
    weight n*Real.cos (2*Real.pi*p*lambda a n-3*Real.pi/4) =
      squareTerm a n+term a n (primePhases p) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := diskPrefix_formula a (i+1) p
  rw [sum_range_succ,← diskPrefix_formula] at h
  simp only [diskPrefix,fullValue,centeredPrefix,meanPrefix,sum_range_succ] at h
  unfold lambda; rw [← Nat.cast_mul]; linarith

theorem diskPrefix_interval (a H p : ℕ) :
    diskPrefix a H p = ∑ n ∈ Ioc 0 H, weight n*Real.cos (2*Real.pi*p*lambda a n-3*Real.pi/4) := by
  induction H with
  | zero => simp [diskPrefix_formula]
  | succ H ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le H),← ih,diskPrefix_formula,diskPrefix_formula,sum_range_succ]
    unfold lambda; rw [← Nat.cast_mul]

theorem squareTerm_tail_uniform {a : ℕ} (ha : 0<a) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, H ≤ M → ∑ n ∈ Ioc H M, |squareTerm a n| < ε := by
  have he : Summable ({m : ℕ | IsSquare (a*m)}.indicator weight) :=
    summable_subtype_iff_indicator.mp (square_weight_summable ha)
  have ht := (he.mul_right (Real.cos (-(3*Real.pi/4)))).abs.hasSum.tendsto_sum_nat
  change Tendsto (fun k ↦ ∑ i ∈ range k, |squareTerm a i|) atTop (𝓝 (∑' i : ℕ, |squareTerm a i|)) at ht
  obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht (ε/2) (by positivity))
  filter_upwards [eventually_ge_atTop N] with H hH
  intro M hM
  have eq : Ioc H M = Ico (H+1) (M+1) := by ext n; simp
  rw [eq,sum_Ico_eq_sub _ (by omega)]
  have h := dist_triangle (∑ i ∈ range (M+1), |squareTerm a i|) (∑' i : ℕ, |squareTerm a i|)
    (∑ i ∈ range (H+1), |squareTerm a i|)
  rw [dist_comm (∑' i : ℕ, |squareTerm a i|),Real.dist_eq] at h
  linarith only [h,le_abs_self ((∑ i ∈ range (M+1), |squareTerm a i|)-(∑ i ∈ range (H+1), |squareTerm a i|)),
    hN (M+1) (by omega),hN (H+1) (by omega)]

def taperLoss (Z n : ℕ) := 1-radialFejer (diskWindow Z) n

theorem taperLoss_bounds (Z n : ℕ) : 0 ≤ taperLoss Z n ∧ |taperLoss Z n| ≤ 1 := by
  obtain ⟨hl,hu⟩ := radialFejer_bounds (diskWindow Z) n
  unfold taperLoss; rw [abs_of_nonneg (sub_nonneg.mpr hu)]; constructor <;> linarith

theorem taper_low (a : ℕ) (ha : 0<a) : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ Z : ℕ in atTop, ∀ p : ℕ,
    |taperFull (taperLoss Z) a (smallRadius Z^2) p| ≤ A/base Z := by
  obtain ⟨W,hW,hw⟩ := weight_bound
  obtain ⟨P,_,h⟩ := diskWindow_bounds a ha
  refine ⟨16*W,by positivity,?_⟩
  filter_upwards [h,base_atTop.eventually_ge_atTop 2,eventually_ge_atTop 1] with Z hZ ht hz
  intro p
  let L := diskWindow Z
  let B := smallRadius Z
  let t := base Z
  have par := hZ (2*Z) (by omega) le_rfl
  have lp : 0<L := lt_of_lt_of_le (by decide : 0<2) par.degree
  have lpos : (0:ℝ)<L := by exact_mod_cast lp
  have t1 : 1≤t := by change 2≤t at ht; linarith
  have t0 : 0<t := by linarith
  have bpos : 0≤(B:ℝ) := Nat.cast_nonneg _
  have small : (B:ℝ) ≤ t^5 := Nat.floor_le (by positivity)
  have point (n : ℕ) (hn : n ∈ Ioc 0 (B^2)) :
      |taperLoss Z n*weight n*Real.cos (2*Real.pi*p*lambda a n-3*Real.pi/4)| ≤ 2*B/L*W := by
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hn
    have root : Real.sqrt n ≤ B := Real.sqrt_le_iff.mpr ⟨bpos,by exact_mod_cast hi⟩
    have loss := (radialFejer_loss lp n).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left root (by norm_num : (0:ℝ)≤2)) lpos.le)
    have wt := (hw n).trans (mul_le_of_le_one_right hW
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast lo) (by norm_num)))
    rw [abs_mul,abs_mul,abs_of_nonneg (taperLoss_bounds Z n).1,abs_of_nonneg (weight_nonneg _)]
    apply (mul_le_of_le_one_right (mul_nonneg (taperLoss_bounds Z n).1 (weight_nonneg _)) (Real.abs_cos_le_one _)).trans
    exact mul_le_mul loss wt (weight_nonneg _) (by positivity)
  unfold taperFull
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum point).trans
  simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul,Nat.cast_pow]
  change (B:ℝ)^2*(2*B/L*W) ≤ 16*W/t
  rw [show (B:ℝ)^2*(2*B/L*W)=2*W*(B:ℝ)^3/L by ring,div_le_div_iff₀ lpos t0]
  calc
    _ ≤ 2*W*(t^5)^3*t := by gcongr
    _ = 2*W*t^16 := by ring
    _ ≤ 2*W*t^7500 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by decide)) (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left par.degree_lower (by positivity : 0≤W)]

theorem taper_diff_split (a p H M Z : ℕ) (hHM : H ≤ M) :
    diskPrefix a M p-taperFull (radialFejer (diskWindow Z)) a M p =
      taperFull (taperLoss Z) a H p +
      (∑ n ∈ Ioc H M, taperLoss Z n*squareTerm a n) +
      (taperCentered (taperLoss Z) a M p-taperCentered (taperLoss Z) a H p) := by
  rw [diskPrefix_interval,taperFull,← sum_sub_distrib]
  let V (n : ℕ) := weight n*Real.cos (2*Real.pi*p*lambda a n-3*Real.pi/4)
  have factor (n : ℕ) : V n-radialFejer (diskWindow Z) n*weight n*Real.cos (2*Real.pi*p*lambda a n-3*Real.pi/4)=taperLoss Z n*V n := by
    dsimp [taperLoss,V]; ring
  change (∑ n ∈ Ioc 0 M, (V n-radialFejer (diskWindow Z) n*weight n*
    Real.cos (2*Real.pi*p*lambda a n-3*Real.pi/4))) = _
  simp_rw [factor]
  unfold taperCentered taperFull
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le H) hHM,sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
    sum_union (Ioc_disjoint_Ioc_of_le le_rfl),add_sub_cancel_left,add_assoc,← sum_add_distrib]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl; intros; dsimp [V]; ring
  · apply sum_congr rfl; intro n hn
    rw [← mul_add]; apply congrArg; exact diskTerm_split a p n ((Nat.zero_le H).trans_lt (mem_Ioc.mp hn).1)

end CommonPrime
