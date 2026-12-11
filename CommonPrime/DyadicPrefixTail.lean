module

public import CommonPrime.HaarPrefixTail
public import CommonPrime.DiskRecovery

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Filter Finset PrimeSum
open scoped Topology

private theorem dyadic_unscale_pi {f : ℕ → ℝ} {Z : ℕ} {R : ℝ}
    (h : dyadicSquare Z (fun p ↦ π*f p) ≤ R) : dyadicSquare Z f ≤ R/π^2 := by
  rw [dyadicSquare_smul] at h
  exact (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])

/-- Simultaneous threshold in the dyadic height and uniformity in all smaller
original-norm cutoffs. The tapered approximation is to the full closed count. -/
theorem dyadic_disk_prefix_tail (a : ℕ) (ha : 0 < a) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ Z : ℕ in atTop, ∀ H : ℕ, 0 < H → H ≤ smallRadius Z^2 →
      dyadicSquare Z (fun p ↦ diskError a p-diskPrefix a H p) ≤
        C*(1/(H:ℝ)^(3/8:ℝ)+1/base Z) := by
  obtain ⟨A,hA,happrox⟩ := tapered_disk_approximation a ha
  obtain ⟨W,hW,hloss⟩ := taper_low a ha
  obtain ⟨U,hU,hupper⟩ := taperCentered_upper a ha
  obtain ⟨L,hL,hlow⟩ := lowCentered_bound a ha
  obtain ⟨B,hB,htail⟩ := disk_coefficient_tails a ha
  obtain ⟨V,hV,hsharp⟩ := smallUpper_bound a ha
  let C := 16*(A^2+W^2+B^2+U/π^2)+4*(B^2+V/π^2+B+L)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [happrox,hloss,hupper,hlow,hsharp,smallRadius_bounds,
    base_atTop.eventually_ge_atTop 1] with Z hA' hW' hU' hL' hV' hS ht
  intro H hH hHS
  let t := base Z
  let S := smallRadius Z^2
  let M (p : ℕ) := movingCutoff p^2
  let q := 1/(H:ℝ)^(3/8:ℝ) + 1/t
  have t1 : 1 ≤ t := ht
  have t0 : 0 < t := by linarith
  have hpos : 0 < (H:ℝ) := by exact_mod_cast hH
  have qH : 1/(H:ℝ)^(3/8:ℝ) ≤ q := le_add_of_nonneg_right (by positivity)
  have qt : 1/t ≤ q := le_add_of_nonneg_left (by positivity)
  have lin (k : ℝ) (hk : 0 ≤ k) : k/t ≤ k*q := by
    simpa only [one_div, div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left qt hk
  have coh (k : ℝ) (hk : 0 ≤ k) : k/(H:ℝ)^(3/8:ℝ) ≤ k*q := by
    simpa only [one_div, div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left qH hk
  have sqt (k : ℝ) : (k/t)^2 ≤ k^2*q := by
    rw [div_pow]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) t0 (by nlinarith only [t1,sq_nonneg (t-1)])).trans
      (lin _ (sq_nonneg _))
  have hm (p : ℕ) (hp : p ∈ dyadicPrimes3 Z) : S ≤ M p :=
    Nat.pow_le_pow_left (hS.2.2.trans (movingCutoff_mono (mem_Ioc.mp (mem_dyadicPrimes3.mp hp).1).1.le)) 2
  have tail (m : ℕ) : ∑ n ∈ Ioc S m, |squareTerm a n| ≤ B/(H:ℝ)^(3/16:ℝ) := by
    apply le_trans _ (htail H m hH).2
    exact sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc hHS le_rfl) fun n _ _ ↦ abs_nonneg _
  let e (p : ℕ) := diskError a p-taperFull (radialFejer (diskWindow Z)) a (M p) p
  let loss (p : ℕ) := -taperFull (taperLoss Z) a S p
  let squares (p : ℕ) := -(∑ n ∈ Ioc S (M p), taperLoss Z n*squareTerm a n)
  let high (p : ℕ) := -(taperCentered (taperLoss Z) a (M p) p-taperCentered (taperLoss Z) a S p)
  let sharp (p : ℕ) := diskError a p-diskPrefix a (M p) p
  have he : dyadicSquare Z e ≤ A^2*q := by
    apply le_trans _ (sqt A)
    apply dyadicSquare_le_of_abs (by positivity)
    intro p hp
    exact hA' p (mem_Ioc.mp (mem_dyadicPrimes3.mp hp).1).1 (mem_Ioc.mp (mem_dyadicPrimes3.mp hp).1).2
  have h_loss : dyadicSquare Z loss ≤ W^2*q := by
    apply le_trans _ (sqt W)
    apply dyadicSquare_le_of_abs (by positivity)
    intro p _
    simpa only [loss,abs_neg] using hW' p
  have h_sq : dyadicSquare Z squares ≤ B^2*q := by
    apply le_trans _ (coh _ (sq_nonneg _))
    rw [← coherent_bound_sq hH]
    apply dyadicSquare_le_of_abs (by positivity)
    intro p _
    dsimp only [squares]; rw [abs_neg]
    apply (abs_sum_le_sum_abs ..).trans
    apply le_trans _ (tail (M p))
    apply sum_le_sum
    intro n _
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (taperLoss_bounds Z n).2
  have h_high : dyadicSquare Z high ≤ (U/π^2)*q := by
    have hu := dyadic_unscale_pi (hU' (taperLoss Z) (fun n ↦ (taperLoss_bounds Z n).2))
    have negEq : dyadicSquare Z high = dyadicSquare Z (fun p ↦
        taperCentered (taperLoss Z) a (M p) p-taperCentered (taperLoss Z) a S p) := by
      simp only [dyadicSquare,high,neg_sq]
    rw [negEq]
    apply hu.trans
    calc U/t/π^2 = (U/π^2)/t := by ring
         _ ≤ _ := lin _ (by positivity)
  have h_sharp : dyadicSquare Z sharp ≤ 4*((A^2+W^2+B^2+U/π^2)*q) := by
    have eq : dyadicSquare Z sharp = dyadicSquare Z (fun p ↦ e p+loss p+squares p+high p) := by
      unfold dyadicSquare; congr 1; apply sum_congr rfl; intro p hp
      apply congrArg (·^2)
      dsimp only [sharp,e,loss,squares,high]
      linarith only [taper_diff_split a p S (M p) Z (hm p hp)]
    rw [eq]
    apply (dyadic_four ..).trans
    linarith only [he,h_loss,h_sq,h_high]
  let g (p : ℕ) := meanPrefix a (M p)-meanPrefix a H
  have hg : dyadicSquare Z g ≤ B^2*q := by
    apply le_trans _ (coh _ (sq_nonneg _))
    rw [← coherent_bound_sq hH]
    apply dyadicSquare_le_of_abs (by positivity)
    intro p hp
    exact (meanPrefix_sub_bound a H (M p) (hHS.trans (hm p hp))).trans (htail H (M p) hH).2
  have hv : dyadicSquare Z (smallUpper a Z) ≤ V/π^2*q := by
    apply (dyadic_unscale_pi hV').trans
    calc V/t/π^2 = (V/π^2)/t := by ring
         _ ≤ _ := lin _ (by positivity)
  have hl : dyadicSquare Z (lowCentered a H Z) ≤ (B+L)*q := by
    apply (hL' H hHS).trans
    have ht19 : t ≤ t^19 := le_self_pow₀ t1 (by decide)
    have hl19 := (div_le_div_of_nonneg_left hL t0 ht19).trans (lin L hL)
    linarith only [(htail H S hH).1.trans (coh B hB),hl19]
  have eq : (fun p ↦ diskError a p-diskPrefix a H p) =
      fun p ↦ sharp p+g p+smallUpper a Z p+lowCentered a H Z p := by
    funext p; simp only [sharp,g,M,smallUpper,lowCentered,diskPrefix,fullValue]; ring
  rw [eq]
  apply (dyadic_four ..).trans
  change _ ≤ C*q
  dsimp only [C]
  linarith only [h_sharp,hg,hv,hl]

end CommonPrime
