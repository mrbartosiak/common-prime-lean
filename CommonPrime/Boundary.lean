module

public import CommonPrime.PrimeRisk
public import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset

abbrev Disk (Q : ℕ) := {z : ℤ × ℤ // z.1^2 + z.2^2 ≤ (Q : ℤ)}

def diskShells (Q : ℕ) : Disk Q ≃ ((k : Fin (Q+1)) × Rep k.val) where
  toFun := fun ⟨z,h⟩ ↦
    let t := z.1^2 + z.2^2
    have ht : 0 ≤ t := add_nonneg (sq_nonneg _) (sq_nonneg _)
    ⟨⟨t.toNat,by omega⟩,⟨z,(Int.toNat_of_nonneg ht).symm⟩⟩
  invFun := fun ⟨k,z⟩ ↦ ⟨z.val,by rw [z.property]; exact_mod_cast Nat.le_of_lt_succ k.isLt⟩
  left_inv := fun _ ↦ rfl
  right_inv := by
    rintro ⟨⟨k,hk⟩,⟨z,hz⟩⟩
    dsimp
    change z.1^2+z.2^2 = (k:ℤ) at hz
    have h : k = (z.1^2+z.2^2).toNat := by rw [hz]; simp
    subst k; rfl

theorem closedCount_shells (Q : ℕ) : closedCount Q = ∑ n ∈ range (Q+1), r₂ n := by
  rw [closedCount,Nat.card_congr (diskShells Q),Nat.card_sigma]
  exact Fin.sum_univ_eq_sum_range r₂ (Q+1)

private theorem inert_divides {p : ℕ} (hp : p.Prime) (hr : p%4 = 3) {s t : ℤ}
    (h : (p : ℤ) ∣ s^2+t^2) : (p : ℤ) ∣ s ∧ (p : ℤ) ∣ t := by
  let : Fact p.Prime := ⟨hp⟩
  let z : GaussianInt := ⟨s,t⟩
  have hn : z.norm = s^2+t^2 := by simp [z,Zsqrtd.norm,sq]
  have hg : (p : GaussianInt) ∣ z * star z := by
    rw [← Zsqrtd.norm_eq_mul_conj,hn]
    obtain ⟨k,hk⟩ := h
    exact ⟨k,by rw [hk]; push_cast; rfl⟩
  have hd : (p : GaussianInt) ∣ z := by
    rcases ((GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hr).dvd_or_dvd hg with h | h
    · exact h
    · obtain ⟨k,hk⟩ := h
      exact ⟨star k,by simpa [mul_comm] using congrArg star hk⟩
  obtain ⟨k,hk⟩ := hd
  exact ⟨⟨k.re,by simpa [z,Zsqrtd.re_mul] using congrArg Zsqrtd.re hk⟩,
    ⟨k.im,by simpa [z,Zsqrtd.im_mul] using congrArg Zsqrtd.im hk⟩⟩

def inertScaleEquiv (a p : ℕ) (hp : p.Prime) (hr : p%4 = 3) :
    Rep a ≃ Rep (a*p^2) where
  toFun z := ⟨((p:ℤ)*z.val.1,(p:ℤ)*z.val.2),by
    change ((p:ℤ)*z.val.1)^2+((p:ℤ)*z.val.2)^2 = _
    push_cast; linear_combination (p:ℤ)^2 * z.property⟩
  invFun z := ⟨(z.val.1/p,z.val.2/p),by
    obtain ⟨h₁,h₂⟩ := inert_divides hp hr (s := z.val.1) (t := z.val.2)
      (by rw [z.property]; exact ⟨(a:ℤ)*p,by push_cast; ring⟩)
    obtain ⟨s,hs⟩ := h₁
    obtain ⟨t,ht⟩ := h₂
    have hh := z.property
    change (z.val.1/(p:ℤ))^2 + (z.val.2/(p:ℤ))^2 = _
    have hpn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hs,ht,Int.mul_ediv_cancel_left _ hpn,Int.mul_ediv_cancel_left _ hpn]
    rw [hs,ht] at hh
    push_cast at hh
    apply mul_right_cancel₀ (pow_ne_zero 2 hpn)
    linear_combination hh⟩
  left_inv z := by
    apply Subtype.ext; apply Prod.ext <;> exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hp.ne_zero)
  right_inv z := by
    obtain ⟨h₁,h₂⟩ := inert_divides hp hr (s := z.val.1) (t := z.val.2)
      (by rw [z.property]; exact ⟨(a:ℤ)*p,by push_cast; ring⟩)
    exact Subtype.ext (Prod.ext (Int.mul_ediv_cancel' h₁) (Int.mul_ediv_cancel' h₂))

theorem inert_jump (a p : ℕ) (hp : p.Prime) (hr : p%4 = 3) : r₂ (a*p^2) = r₂ a :=
  Nat.card_congr (inertScaleEquiv a p hp hr).symm

/-- The two moving truncations give one final interval in the integer sampling variable. -/
theorem moving_support (K : ℕ → ℕ) (hK : Monotone K) (m n : ℕ) {v w : ℕ} (h : v ≤ w)
    (hv : m ≤ K v^2 ∧ n ≤ K v^2) : m ≤ K w^2 ∧ n ≤ K w^2 :=
  ⟨hv.1.trans (Nat.pow_le_pow_left (hK h) _),hv.2.trans (Nat.pow_le_pow_left (hK h) _)⟩

/-- The actual moving cutoff in Lemma 4. -/
def movingCutoff (v : ℕ) := ⌊(v:ℝ)^(3/4:ℝ)⌋₊

theorem movingCutoff_mono : Monotone movingCutoff := fun _ _ h ↦
  Nat.floor_mono (Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num))

/-- The simultaneous support on each dyadic block is an integer interval. -/
theorem movingCutoff_interval (m n Z : ℕ) :
    ∃ k : ℕ, {v : ℕ | Z < v ∧ v ≤ 2*Z ∧ m ≤ movingCutoff v^2 ∧ n ≤ movingCutoff v^2} =
      Set.Icc k (2*Z) := by
  classical
  by_cases he : ∃ v, Z < v ∧ v ≤ 2*Z ∧ m ≤ movingCutoff v^2 ∧ n ≤ movingCutoff v^2
  · refine ⟨Nat.find he, ?_⟩
    ext v
    constructor
    · intro hv; exact ⟨Nat.find_min' he hv,hv.2.1⟩
    · rintro ⟨hkv,hv⟩
      obtain ⟨hZ,_,ht⟩ := Nat.find_spec he
      exact ⟨hZ.trans_le hkv,hv,moving_support _ movingCutoff_mono m n hkv ht⟩
  · refine ⟨2*Z+1, ?_⟩
    ext v
    exact ⟨fun h ↦ False.elim (he ⟨v,h⟩), fun ⟨h,h'⟩ ↦ False.elim (by omega)⟩

/-- Auxiliary half-weighted count at an integral squared radius, with the origin included. -/
def halfCount (Q : ℕ) : ℝ := (∑ n ∈ range Q, (r₂ n:ℝ)) + (r₂ Q:ℝ)/2

theorem closed_minus_half (a p : ℕ) (hp : p.Prime) (hr : p%4 = 3) :
    (closedCount (a*p^2):ℝ) - halfCount (a*p^2) = (r₂ a:ℝ)/2 := by
  rw [closedCount_shells, sum_range_succ, Nat.cast_add, Nat.cast_sum, halfCount, inert_jump a p hp hr]
  ring

end CommonPrime
