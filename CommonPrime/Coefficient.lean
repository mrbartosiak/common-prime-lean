module

public import CommonPrime.FactorBound
public import CommonPrime.Representation
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finite
public import Mathlib.Data.Multiset.Interval
public import Mathlib.Analysis.PSeries

@[expose] public section
noncomputable section
namespace CommonPrime
open UniqueFactorizationMonoid Finset

private abbrev G := GaussianInt
private def N : G →* ℕ := {
  toFun := fun z ↦ z.norm.natAbs
  map_one' := by simp
  map_mul' := fun x y ↦ by simp [Zsqrtd.norm_mul, Int.natAbs_mul]
}

private theorem norm_coords (z : G) : (N z : ℤ) = z.re^2 + z.im^2 := by
  change (z.norm.natAbs : ℤ) = _
  rw [Int.natCast_natAbs, abs_of_nonneg (Zsqrtd.norm_nonneg (by decide) _)]
  simp [Zsqrtd.norm, sq]

@[irreducible] private def box (B : ℕ) : Finset G :=
  ((Icc (-(B : ℤ)) B) ×ˢ (Icc (-(B : ℤ)) B)).image
    (fun p ↦ (⟨p.1,p.2⟩ : G))

private theorem mem_box {z : G} {B : ℕ} (h : N z ≤ B) : z ∈ box B := by
  have hh : (N z : ℤ) ≤ B := by exact_mod_cast h
  rw [norm_coords] at hh
  unfold box
  apply mem_image.mpr
  refine ⟨(z.re,z.im),mem_product.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,mem_Icc.mpr ⟨?_,?_⟩⟩,rfl⟩ <;>
    nlinarith [sq_nonneg z.re, sq_nonneg z.im, Int.le_self_sq z.re, Int.le_self_sq (-z.re),
      Int.le_self_sq z.im, Int.le_self_sq (-z.im)]

private theorem unit_norm (u : Gˣ) : N (u : G) = 1 :=
  Zsqrtd.norm_eq_one_iff.mpr u.isUnit

local instance gaussianNormalization : StrongNormalizationMonoid GaussianInt :=
  UniqueFactorizationMonoid.strongNormalizationMonoid

private theorem divisor_budget (d : ℕ) (hd : 0 < d) (z : G) (hz : z ≠ 0) :
    (Iic (normalizedFactors z)).card ^ d ≤
      (d^d)^(box (2^d)).card * N z := by
  classical
  let s := normalizedFactors z
  let B := box (2^d)
  have hn : ∏ p ∈ s.toFinset, N p ^ s.count p = N z := by
    obtain ⟨u,hu⟩ := prod_normalizedFactors hz
    rw [← hu, map_mul, unit_norm, mul_one]
    rw [Finset.prod_multiset_count s, map_prod]
    simp
  rw [Multiset.card_Iic, ← Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ s.toFinset, ((if p ∈ B then d^d else 1) * (N p)^s.count p) := by
      apply Finset.prod_le_prod ; intro p hp
      have hprime := prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp : p ∈ normalizedFactors z)
      have hnorm : 2 ≤ N p := by
        have h₀ : N p ≠ 0 := by
          intro h
          have hz' : p.norm = 0 := Int.natAbs_eq_zero.mp h
          exact hprime.ne_zero ((Zsqrtd.norm_eq_zero_iff (by decide) p).mp hz')
        have h₁ : N p ≠ 1 := fun h ↦ hprime.not_isUnit (Zsqrtd.norm_eq_one_iff.mp h)
        omega
      by_cases h : p ∈ B
      · simp only [h, ↓reduceIte]
        exact (small_factor d hd _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnorm _))
      · simp only [h, ↓reduceIte, one_mul]
        have hl : 2^d ≤ N p := by
          exact le_of_not_ge (fun hle ↦ h (mem_box hle))
        calc
          _ ≤ (2^(s.count p))^d := Nat.pow_le_pow_left (exponent_le_pow _) _
          _ = (2^d)^(s.count p) := by rw [← pow_mul, Nat.mul_comm, pow_mul]
          _ ≤ _ := Nat.pow_le_pow_left hl _
    _ = (d^d)^(s.toFinset ∩ B).card * N z := by
      rw [prod_mul_distrib, prod_ite_mem, prod_const, hn]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (pow_pos hd _)
      (card_le_card inter_subset_right))

/-- A subpower bound for the signed, ordered representation count.
It counts Gaussian divisors of the rational integer n. -/
theorem r₂_all_power_bounds (d : ℕ) (hd : 0 < d) : ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 → r₂ n ^ d ≤ C * n^2 := by
  classical
  refine ⟨(box 1).card^d * (d^d)^(box (2^d)).card, fun n hn ↦ ?_⟩
  have hn' : (n : G) ≠ 0 := by exact_mod_cast hn
  let s := normalizedFactors (n : G)
  let t : Finset G := ((box 1) ×ˢ (Iic s)).image (fun p ↦ p.2.prod * p.1)
  let toG (x : Rep n) : G := ⟨x.val.1,x.val.2⟩
  have hnorm (x : Rep n) : (toG x).norm = (n : ℤ) := by
    simpa [toG, Zsqrtd.norm, sq] using x.property
  have ht (x : Rep n) : toG x ∈ t := by
    have hd : toG x ∣ (n : G) := ⟨star (toG x), by
      rw [← Zsqrtd.norm_eq_mul_conj, hnorm]; simp⟩
    have hx : toG x ≠ 0 := fun h ↦ hn' (zero_dvd_iff.mp (h ▸ hd))
    obtain ⟨u,hu⟩ := prod_normalizedFactors hx
    apply mem_image.mpr
    exact ⟨((u : G),normalizedFactors (toG x)), mem_product.mpr ⟨mem_box (unit_norm u).le,
      mem_Iic.mpr ((dvd_iff_normalizedFactors_le_normalizedFactors hx hn').mp hd)⟩,hu⟩
  let f (x : Rep n) : t := ⟨toG x,ht x⟩
  have hcard : r₂ n ≤ t.card := by
    simpa [r₂] using Nat.card_le_card_of_injective f (fun x y h ↦
      Subtype.ext (Prod.ext (congrArg (fun z : t ↦ z.val.re) h)
        (congrArg (fun z : t ↦ z.val.im) h)))
  have htcard : t.card ≤ (box 1).card * (Iic s).card := card_product _ _ ▸ card_image_le
  have hN : N (n : G) = n^2 := by
    change (Zsqrtd.norm (n : G)).natAbs = _; simp [Zsqrtd.norm_natCast, sq, Int.natAbs_mul]
  calc
    _ ≤ ((box 1).card * (Iic s).card)^d := Nat.pow_le_pow_left (hcard.trans htcard) _
    _ = (box 1).card^d * (Iic s).card^d := mul_pow ..
    _ ≤ _ := by rw [mul_assoc, ← hN]; exact Nat.mul_le_mul_left _ (divisor_budget d hd _ hn')

theorem r₂_power_bound : ∃ C : ℕ, ∀ n : ℕ, n ≠ 0 → r₂ n ^ 16 ≤ C * n^2 :=
  r₂_all_power_bounds 16 (by decide)

end CommonPrime
