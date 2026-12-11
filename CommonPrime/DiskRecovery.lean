module

public import CommonPrime.WindowApproximation
public import CommonPrime.TaperComparison
public import CommonPrime.SharpTransfer
public import CommonPrime.PhaseAverages

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Filter Finset PrimeSum
open scoped Topology

/-- Sharp recovery at the manuscript's actual moving outer radius, with full
weight on the boundary, for each fixed positive integral scale. -/
theorem movingApproximation_disk (a : ℕ) (ha : 0<a) : MovingApproximation a := by
  obtain ⟨A,hA,happrox⟩ := tapered_disk_approximation a ha
  obtain ⟨W,hW,hlow⟩ := taper_low a ha
  obtain ⟨C,hC,hupper⟩ := taperCentered_upper a ha
  have decay (c : ℝ) : Tendsto (fun Z ↦ c/base Z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop base_atTop
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall (fun Z ↦ hb.trans_le (dyadicSquare_nonneg Z _))
  · intro ε hε
    let δ := ε/32
    have hδ : 0<δ := by dsimp [δ]; positivity
    obtain ⟨N,hN⟩ := eventually_atTop.mp (squareTerm_tail_uniform ha (Real.sqrt_pos.mpr hδ))
    filter_upwards [happrox,hlow,hupper,smallRadius_bounds,smallRadius_atTop.eventually_ge_atTop N,
      (decay A).eventually (Iio_mem_nhds (Real.sqrt_pos.mpr hδ)),(decay W).eventually (Iio_mem_nhds (Real.sqrt_pos.mpr hδ)),
      (decay C).eventually (Iio_mem_nhds (show 0<Real.pi^2*δ by positivity))] with Z hp hw hu hb hn hA' hW' hC'
    let H := smallRadius Z^2
    let M (p : ℕ) := movingCutoff p^2
    let e (p : ℕ) := diskError a p-taperFull (radialFejer (diskWindow Z)) a (M p) p
    let low (p : ℕ) := -taperFull (taperLoss Z) a H p
    let coh (p : ℕ) := -(∑ n ∈ Ioc H (M p), taperLoss Z n*squareTerm a n)
    let up (p : ℕ) := -(taperCentered (taperLoss Z) a (M p) p-taperCentered (taperLoss Z) a H p)
    have hm (p : ℕ) (h : p ∈ dyadicPrimes3 Z) : H ≤ M p :=
      Nat.pow_le_pow_left (hb.2.2.trans (movingCutoff_mono (mem_Ioc.mp (mem_dyadicPrimes3.mp h).1).1.le)) 2
    have sq (f : ℕ → ℝ) (hf : ∀ p ∈ dyadicPrimes3 Z, |f p| ≤ Real.sqrt δ) : dyadicSquare Z f ≤ δ :=
      (dyadicSquare_le_of_abs (Real.sqrt_nonneg _) hf).trans_eq (Real.sq_sqrt hδ.le)
    have he := sq e (fun p h ↦ (hp p (mem_Ioc.mp (mem_dyadicPrimes3.mp h).1).1 (mem_Ioc.mp (mem_dyadicPrimes3.mp h).1).2).trans (le_of_lt (show A/base Z < Real.sqrt δ from hA')))
    have hlow' : dyadicSquare Z low ≤ δ := by
      apply sq; intro p _
      dsimp only [low]; rw [abs_neg]
      exact (hw p).trans (le_of_lt (show W/base Z < Real.sqrt δ from hW'))
    have hcoh : dyadicSquare Z coh ≤ δ := by
      apply sq; intro p h
      dsimp only [coh]; rw [abs_neg]; apply (abs_sum_le_sum_abs ..).trans
      apply le_trans _ (hN H (hn.trans (Nat.le_self_pow (by decide) _)) (M p) (hm p h)).le
      apply sum_le_sum; intro n _
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (taperLoss_bounds Z n).2
    have hup : dyadicSquare Z up ≤ δ := by
      have hh := hu (taperLoss Z) (fun n ↦ (taperLoss_bounds Z n).2)
      rw [dyadicSquare_smul] at hh
      have hh' := hh.trans (le_of_lt (show C/base Z < Real.pi^2*δ from hC'))
      apply le_trans (le_of_eq _) (le_of_mul_le_mul_left hh' (by positivity : 0<Real.pi^2))
      unfold dyadicSquare; congr 1; apply sum_congr rfl; intro p _
      dsimp only [up,M,H]; ring
    have eq : dyadicSquare Z (fun p ↦ diskError a p-diskPrefix a (M p) p) =
        dyadicSquare Z (fun p ↦ e p+low p+coh p+up p) := by
      unfold dyadicSquare; congr 1; apply sum_congr rfl; intro p h
      apply congrArg (·^2)
      dsimp only [e,low,coh,up]
      linarith only [taper_diff_split a p H (M p) Z (hm p h)]
    change dyadicSquare Z (fun p ↦ diskError a p-diskPrefix a (M p) p) < ε
    rw [eq]; apply (dyadic_four ..).trans_lt
    dsimp [δ] at he hlow' hcoh hup
    linarith only [he,hlow',hcoh,hup,hε]

end CommonPrime
