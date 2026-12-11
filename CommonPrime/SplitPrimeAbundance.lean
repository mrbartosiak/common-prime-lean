module

public import CommonPrime.PrimeBlocks
public import CommonPrime.SourceRadicals

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Filter Finset
open scoped Topology

def splitPrimes (Y : ℕ) := (Ioc 0 Y).filter (fun p ↦ p.Prime ∧ p ≡ 1 [MOD 4])
def dyadicSplit (Y : ℕ) := splitPrimes (2*Y) \ splitPrimes Y

theorem dyadicSplit_mem {q Y : ℕ} (h : q ∈ dyadicSplit Y) :
    Y < q ∧ q ≤ 2*Y ∧ q.Prime ∧ q%4=1 := by
  simp only [dyadicSplit,splitPrimes,Nat.ModEq] at h
  grind

/-- Sufficiently many distinct prime sources for the Haar marginal. -/
theorem dyadicSplit_mass : ∀ᶠ Y : ℕ in atTop, (Y:ℝ)^(3/4:ℝ) ≤ 10*(dyadicSplit Y).card := by
  have hd : Tendsto (fun Y : ℕ ↦ ((splitPrimes Y).card:ℝ)*Real.log Y/Y) atTop (𝓝 (1/2)) := by
    have hh := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 4) (a := 1) (by decide)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def,splitPrimes,Nat.floor_natCast,show Nat.totient 4 = 2 by decide,
      Nat.cast_ofNat,one_div] using hh
  have hm : Monotone splitPrimes := by
    intro x y h q hq
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hq).1).1,
      (mem_Ioc.mp (mem_filter.mp hq).1).2.trans h⟩,(mem_filter.mp hq).2⟩
  have hlog := ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/4)).bound (by norm_num : (0:ℝ)<1))
  filter_upwards [dyadic_card_of_density splitPrimes hm hd,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog,eventually_ge_atTop 1] with Y hc hl hy
  have Y0 : (0:ℝ)<Y := by exact_mod_cast hy
  have hl' : Real.log Y ≤ (Y:ℝ)^(1/4:ℝ) := by
    simpa only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hy : (1:ℝ) ≤ Y)),
      abs_of_nonneg (Real.rpow_nonneg Y0.le _)] using hl
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos Y0 (1/4:ℝ))
  rw [← Real.rpow_add Y0]; norm_num
  exact hc.1.trans (mul_le_mul_of_nonneg_left hl' (by positivity))

theorem split_weight_lower {Y q : ℕ} (_hy : 0 < Y) (hq : q ∈ dyadicSplit Y) :
    (8/Real.pi)^2/2*(2*(Y:ℝ))^(-(3/2:ℝ)) ≤ weight q^2/2 := by
  obtain ⟨_,hqY,hp,hr⟩ := dyadicSplit_mem hq
  have he := r₂_split_coprime q 1 hp hr hp.not_dvd_one
  rw [mul_one,r₂_one] at he
  rw [weight,he]
  have hw := Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hp.pos : 0<(q:ℝ))
    (by exact_mod_cast hqY : (q:ℝ) ≤ 2*Y) (by norm_num : -(3/2:ℝ) ≤ 0)
  have heq : ((q:ℝ)^(-(3/4:ℝ)))^2 = (q:ℝ)^(-(3/2:ℝ)) := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num
  calc
    _ ≤ (8/Real.pi)^2/2*(q:ℝ)^(-(3/2:ℝ)) := by gcongr
    _ = _ := by rw [← heq]; push_cast; ring

end CommonPrime
