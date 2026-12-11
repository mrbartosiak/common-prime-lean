module

public import CommonPrime.PrefixMoments
public import CommonPrime.SmallSplit

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Filter Finset Census PrimeSum
open scoped Topology

/-- Finite second moment with an explicit diagonal and a uniform bound on
all off-diagonal correlations. The finite sample can be empty. -/
theorem finite_square_bound (s V : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hd : ∀ i ∈ s, (∑ p ∈ V, f i p*f i p)/V.card ≤ 1)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∑ p ∈ V, f i p*f j p)/V.card ≤ δ) :
    (∑ p ∈ V, (∑ i ∈ s, w i*f i p)^2)/V.card ≤
      (∑ i ∈ s, w i^2)+δ*(∑ i ∈ s, w i)^2 := by
  let c (i j : ℕ) := (∑ p ∈ V, f i p*f j p)/V.card
  have cmp (i : ℕ) (hi : i ∈ s) (j : ℕ) (hj : j ∈ s) :
      (w i*w j)*c i j ≤ (if i=j then w i^2 else 0)+δ*(w i*w j) := by
    by_cases he : i=j
    · subst j; simp only [↓reduceIte]
      apply le_trans (mul_le_mul_of_nonneg_left (hd i hi) (mul_nonneg (hw i hi) (hw i hi)))
      rw [mul_one,← sq]; exact le_add_of_nonneg_right (mul_nonneg hδ (sq_nonneg _))
    · simp only [he,↓reduceIte,zero_add]; rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (h i hi j hj he) (mul_nonneg (hw i hi) (hw j hj))
  have expd (p : ℕ) : (∑ i ∈ s, w i*f i p)^2 = ∑ i ∈ s, ∑ j ∈ s, (w i*w j)*(f i p*f j p) := by
    rw [sq,sum_mul]; apply sum_congr rfl; intro i _; rw [mul_sum]; apply sum_congr rfl; intros; ring
  calc
    _ = ∑ i ∈ s, ∑ j ∈ s, (w i*w j)*c i j := by
      simp_rw [expd]
      rw [sum_comm,sum_div]; apply sum_congr rfl; intro i _
      rw [sum_comm,sum_div]; apply sum_congr rfl; intro j _
      rw [← mul_sum,mul_div_assoc]
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if i=j then w i^2 else 0)+δ*(w i*w j)) :=
      sum_le_sum (fun i hi ↦ sum_le_sum (cmp i hi))
    _ = _ := by
      simp only [sum_add_distrib,← mul_sum]
      congr 1
      · apply sum_congr rfl; intro i hi; simp [hi]
      · rw [← sum_mul,sq]

def lowCentered (a H Z p : ℕ) := centeredPrefix a (smallRadius Z^2) (primePhases p) -
  centeredPrefix a H (primePhases p)

private def lowSet (a H Z : ℕ) := (Ioc H (smallRadius Z^2)).filter (fun n ↦ ¬IsSquare (a*n))

private theorem low_expansion (a H Z p : ℕ) (hH : H ≤ smallRadius Z^2) :
    lowCentered a H Z p = ∑ n ∈ lowSet a H Z, weight n*sampledCos (lambda a n) (-(3*Real.pi/4)) p := by
  rw [lowCentered,prefix_interval,prefix_interval,← Ioc_union_Ioc_eq_Ioc (Nat.zero_le H) hH,
    sum_union (Ioc_disjoint_Ioc_of_le le_rfl),add_sub_cancel_left,lowSet,sum_filter]
  apply sum_congr rfl; intro n hn
  exact sampled_term a p n ((Nat.zero_le H).trans_lt (mem_Ioc.mp hn).1)

private theorem correlation {a Z m n : ℕ} (hmn : m ≠ n) {C : ℝ}
    (h : ∀ α : ℝ, (α=lambda a m+lambda a n ∨ (m ≠ n ∧ α=lambda a m-lambda a n)) →
      ‖(∑ p ∈ dyadicPrimes3 Z, osc (p*α))/(dyadicPrimes3 Z).card‖ ≤ C) (d : ℝ) :
    (∑ p ∈ dyadicPrimes3 Z, sampledCos (lambda a m) d p*sampledCos (lambda a n) d p)/(dyadicPrimes3 Z).card ≤ C := by
  let V := dyadicPrimes3 Z
  have he (p : ℕ) : sampledCos (lambda a m) d p*sampledCos (lambda a n) d p =
      (1/2:ℝ)*(sampledCos (lambda a m-lambda a n) 0 p+sampledCos (lambda a m+lambda a n) (d+d) p) := by
    simpa [lambda] using sampledCos_mul (a*m) (a*n) d p
  have hd := (le_abs_self _).trans ((cosine_average_abs V (lambda a m-lambda a n) 0).trans (h _ (Or.inr ⟨hmn,rfl⟩)))
  have hs := (le_abs_self _).trans ((cosine_average_abs V (lambda a m+lambda a n) (d+d)).trans (h _ (Or.inl rfl)))
  simp_rw [he]; rw [← mul_sum,sum_add_distrib,mul_div_assoc,add_div]; change _ ≤ C
  linarith

/-- The diagonal retains its original squared weights. Every other
correlation in the growing lower band gives a uniform vanishing error. -/
theorem lowCentered_bound (a : ℕ) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop,
    ∀ H : ℕ, H ≤ smallRadius Z^2 → dyadicSquare Z (lowCentered a H Z) ≤
      (∑ n ∈ Ioc H (smallRadius Z^2), weight n^2)+C/base Z^19 := by
  obtain ⟨C,hC,h⟩ := dyadic_phase_mean_bound a ha
  obtain ⟨W,hW,hwt⟩ := weight_bound
  refine ⟨C*W^2,by positivity,?_⟩
  filter_upwards [h,base_atTop.eventually_gt_atTop 0] with Z hZ ht
  intro H hH
  let t := base Z
  let B := smallRadius Z
  let s := lowSet a H Z
  let V := dyadicPrimes3 Z
  let f (n : ℕ) := sampledCos (lambda a n) (-(3*Real.pi/4))
  have mem {n : ℕ} (hn : n ∈ s) : 0 < n ∧ Real.sqrt n ≤ B ∧ ¬ IsSquare (a*n) := by
    obtain ⟨hi,hs⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact ⟨by omega,Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hu⟩,hs⟩
  have upper : (B:ℝ) ≤ t^5 := Nat.floor_le (by positivity)
  have mass : (∑ i ∈ s, weight i) ≤ W*t^10 := by
    have hc : s.card ≤ B^2 := by
      apply (card_le_card (filter_subset _ (Ioc H (B^2)))).trans
      rw [Nat.card_Ioc]; omega
    calc
      _ ≤ ∑ _ ∈ s, W := by
        apply sum_le_sum; intro i hi; apply (hwt i).trans
        apply mul_le_of_le_one_right hW
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (mem hi).1) (by norm_num)
      _ = (s.card:ℝ)*W := by simp
      _ ≤ ((t^5)^2)*W := by
        apply mul_le_mul_of_nonneg_right _ hW
        exact (by exact_mod_cast hc : (s.card:ℝ) ≤ (B:ℝ)^2).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) upper 2)
      _ = _ := by ring
  have he := finite_square_bound s V weight f (δ := C/t^39) (by positivity) (fun n _ ↦ weight_nonneg n) ?_ ?_
  · unfold dyadicSquare; simp_rw [low_expansion a H Z _ hH]; apply he.trans
    have hdiag := sum_le_sum_of_subset_of_nonneg (filter_subset (fun n ↦ ¬IsSquare (a*n)) (Ioc H (B^2))) (fun n _ _ ↦ sq_nonneg (weight n))
    apply add_le_add hdiag
    calc
      _ ≤ (C/t^39)*(W*t^10)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun n _ ↦ weight_nonneg n) mass 2) (by positivity)
      _ = _ := by change _ = C*W^2/t^19; field_simp
  · intro i _
    by_cases hx : V.card=0
    · simp [hx]
    apply (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hx : 0 < (V.card:ℝ))).mpr
    calc
      _ ≤ ∑ _ ∈ V, (1:ℝ) := by
        apply sum_le_sum; intro p _
        change Real.cos _ * Real.cos _ ≤ 1
        rw [← sq,← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (Real.abs_cos_le_one _) 2).trans_eq (by norm_num)
      _ = _ := by simp
  · intro m hm n hn hmn
    exact correlation hmn (hZ m n (mem hm).2.1 (mem hn).2.1 (mem hm).2.2) _

end CommonPrime
