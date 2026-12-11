module

public import CommonPrime.Geometric
public import CommonPrime.PrimeBlocks

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open Finset

theorem osc_eq_one_iff (x : ℝ) : osc x = 1 ↔ ∃ j : ℤ, x = j := by
  constructor
  · intro h
    have hh := osc_chord x
    rw [h,sub_self,norm_zero] at hh
    refine ⟨round x,?_⟩
    unfold integerDistance at hh
    linarith only [hh,le_abs_self (x-(round x:ℝ)),neg_abs_le (x-(round x:ℝ))]
  · rintro ⟨j,rfl⟩; exact osc_int j

/-- Four additive characters for the precise residue-three progression. -/
theorem residue3_projector (p : ℕ) (θ : ℝ) :
    (if p%4=3 then osc (p*θ) else 0) =
      (∑ j ∈ range 4, osc (-(3*(j:ℝ)/4))*osc (p*(θ+j/4)))/4 := by
  let t := ((p:ℝ)-3)/4
  have he (j : ℕ) : osc (-(3*(j:ℝ)/4))*osc (p*(θ+j/4)) = osc (p*θ)*osc t^j := by
    rw [← osc_nat_mul,← osc_add,← osc_add]; congr 1; dsimp [t]; ring
  simp_rw [he]; rw [← mul_sum]
  have h4 : osc t^4 = 1 := by
    rw [← osc_nat_mul]; apply (osc_eq_one_iff _).mpr
    exact ⟨(p:ℤ)-3,by dsimp [t]; push_cast; ring⟩
  have ht : osc t=1 ↔ p%4=3 := by
    rw [osc_eq_one_iff]; constructor
    · rintro ⟨j,hj⟩
      have hh : (p:ℤ)-3=4*j := by exact_mod_cast (show (p:ℝ)-3=4*j by dsimp [t] at hj; linarith)
      omega
    · intro h
      refine ⟨(p/4:ℕ),?_⟩
      have hh : p=4*(p/4)+3 := by omega
      have he : (p:ℝ)=4*(p/4:ℕ)+3 := by exact_mod_cast hh
      change ((p:ℝ)-3)/4 = (((p/4:ℕ):ℤ):ℝ)
      rw [Int.cast_natCast]; linarith
  by_cases hp : p%4=3
  · simp [hp,ht.mpr hp]
  · simp only [hp,↓reduceIte]; rw [geom_sum_eq (mt ht.mp hp),h4]; simp

def primePrefix (N : ℕ) (θ : ℝ) := ∑ p ∈ (Ioc 0 N).filter Nat.Prime, osc (p*θ)
def residuePrefix (N : ℕ) (θ : ℝ) := ∑ p ∈ primes3 N, osc (p*θ)

theorem residuePrefix_four (N : ℕ) (θ : ℝ) :
    residuePrefix N θ = (∑ j ∈ range 4, osc (-(3*(j:ℝ)/4))*primePrefix N (θ+j/4))/4 := by
  let S := (Ioc 0 N).filter Nat.Prime
  have he : primes3 N = S.filter (fun p ↦ p%4=3) := by
    ext p; simp only [primes3,S,mem_filter,mem_range,mem_Ioc,Nat.lt_succ_iff]
    constructor
    · rintro ⟨hn,hp,r⟩; exact ⟨⟨⟨hp.pos,hn⟩,hp⟩,r⟩
    · rintro ⟨⟨⟨_,hn⟩,hp⟩,r⟩; exact ⟨hn,hp,r⟩
  rw [residuePrefix,he,sum_filter]
  simp_rw [residue3_projector]
  rw [← sum_div,sum_comm]; congr 1
  apply sum_congr rfl; intro j _; rw [primePrefix,mul_sum]

end CommonPrime.PrimeSum
