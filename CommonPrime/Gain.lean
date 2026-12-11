module

public import CommonPrime.EulerFactors

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset MeasureTheory Euler
open scoped Real

private theorem split_hasProd : HasProd (fun p : Nat.Primes ↦ 1+splitExcess p) splitProduct := by
  let f := fun n : ℕ ↦ 1+splitExcess n
  have hs : Summable (fun n : ℕ ↦ ‖splitExcess (n+1)‖) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : -(3:ℝ) < -1)).comp_injective
      Nat.succ_injective |>.mul_left 10).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by rw [Real.norm_eq_abs,abs_of_nonneg (split_bounds _).1]; exact (split_bounds _).2)
  have he : HasProd (fun n ↦ f (n+1)) splitProduct := (multipliable_one_add_of_summable hs).hasProd
  have hh := he.prod_range_mul (f := f)
  have hf : f 0 = 1 := by simp [f,splitExcess]
  simp only [prod_range_one,hf,one_mul] at hh
  change HasProd (f ∘ (Subtype.val : {p : ℕ // p ∈ {n : ℕ | n.Prime}} → ℕ)) splitProduct
  rw [hasProd_subtype_iff_mulIndicator]
  convert hh using 1
  funext n
  by_cases hn : n.Prime
  · exact Set.mulIndicator_of_mem hn _
  · rw [Set.mulIndicator_of_notMem hn]; simp [f,splitExcess,hn]

theorem square_energy_euler : A = 16*zetaValue 3*splitProduct := by
  have hd := disk_product 2 (by decide)
  change HasProd (fun p : Nat.Primes ↦ factor p 2) _ at hd
  have he := (zeta_product 3 (by norm_num)).mul split_hasProd
  have hf (p : Nat.Primes) := square_local p
  simp_rw [hf] at hd
  have hh := hd.unique he
  unfold A
  linarith

theorem full_energy_euler : S = 16*zetaValue (3/2)^2*betaValue^2/((1+b^2)*zetaValue 3) := by
  have hd := disk_product 1 (by decide)
  change HasProd (fun p : Nat.Primes ↦ factor p 1) _ at hd
  simp only [pow_one] at hd
  have hz : HasProd (fun p : Nat.Primes ↦ (1-t p)⁻¹) (zetaValue (3/2)) := zeta_product _ (by norm_num)
  have hr : HasProd ramified (1+b^2) := by
    let two : Nat.Primes := ⟨2,Nat.prime_two⟩
    convert hasProd_ite_eq two (1+b^2) using 1
    funext p
    have he : p.val = 2 ↔ p = two := ⟨fun h ↦ Subtype.ext h,fun h ↦ congrArg Subtype.val h⟩
    simp only [ramified,he]
  have lhs := (hd.mul (zeta_product 3 (by norm_num))).mul hr
  have rhs := (hz.mul hz).mul (beta_product.mul beta_product)
  have hh := lhs.unique (by convert rhs using 1; funext p; exact full_local p)
  unfold S
  have hq : 0 < zetaValue 3 := by linarith [zeta3_box.1]
  apply (eq_div_iff (mul_pos (by positivity) hq).ne').mpr
  linear_combination 16*hh

/-- §4.1. Reduction in the constant predictor's variance in the concrete disk law. -/
theorem variance_reduction_enclosure :
    0.5129526 < (‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2 ∧
    (‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2 < 0.5129530 :=
  gain_of_euler full_energy_euler square_energy_euler

/-- Corollary 2's fractional reduction for the actual prime sample. The limit
and the eventual enclosure retain the three prime-analytic hypotheses. -/
theorem prime_fractional_reduction (h₁ : SharpTail 1) (h₂ : SharpTail 2)
    (he : FinitePhaseEquidistribution) :
    let gain := fun T ↦
      let v := primeAverage T (fun p ↦ (diskError 1 p - mean 1)^2)
      (v - primeAverage T (fun p ↦ affineError b p ^ 2))/v
    Filter.Tendsto gain Filter.atTop (nhds ((‖centered 1‖^2 - ∫ u, residual u^2 ∂phaseLaw) / ‖centered 1‖^2)) ∧
      ∀ᶠ T in Filter.atTop, 0.5129526 < gain T ∧ gain T < 0.5129530 := by
  obtain ⟨hc,hr⟩ := two_prime_risks h₁ h₂ he
  have hn : ‖centered 1‖^2 ≠ 0 := by
    intro hz; have hh := variance_reduction_enclosure.1; rw [hz,div_zero] at hh; norm_num at hh
  have ht := (hc.sub hr).div hc hn
  exact ⟨ht,ht.eventually (Ioo_mem_nhds variance_reduction_enclosure.1 variance_reduction_enclosure.2)⟩

end CommonPrime
