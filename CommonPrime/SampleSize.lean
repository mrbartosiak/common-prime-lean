module

public import CommonPrime.PrimeRisk

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset Filter
open scoped Topology

/-- WeakPNT specialized to the precise finite sample used by Corollary 2. -/
theorem primes3_density :
    Tendsto (fun T : ℕ ↦ ((primes3 T).card : ℝ)*Real.log T/T) atTop (𝓝 (1/2)) := by
  have he (T : ℕ) : primes3 T = (Ioc 0 T).filter (fun p ↦ p.Prime ∧ p ≡ 3 [MOD 4]) := by
    apply Finset.ext; intro p
    constructor
    · intro hx; obtain ⟨hl,hh,hm⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hh.pos,Nat.le_of_lt_succ (mem_range.mp hl)⟩,hh,hm⟩
    · intro hx; obtain ⟨hl,hh,hm⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hl).2),hh,hm⟩
  have hh := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 4) (a := 3) (by decide)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hφ : Nat.totient 4 = 2 := by decide
  simpa only [Function.comp_def,he,Nat.floor_natCast,hφ,Nat.cast_ofNat,one_div] using hh

end CommonPrime
