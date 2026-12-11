module

public import CommonPrime.EulerSeries

@[expose] public section
noncomputable section
namespace CommonPrime.Euler
open Finset
open scoped Real

def factor (p k : ℕ) := ∑' e : ℕ, (localCount p (e*k):ℝ)^2 * ((t p)^k)^e

private theorem quadratic_series (c x : ℝ) (hx : ‖x‖ < 1) :
    (∑' e : ℕ, (c*e+1)^2*x^e) =
      c^2*(x*(1+x)/(1-x)^3)+2*c*(x/(1-x)^2)+(1-x)⁻¹ := by
  have hh := (((hasSum_sq_mul_geometric_of_norm_lt_one hx).mul_left (c^2)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hx).mul_left (2*c))).add
      (hasSum_geometric_of_norm_lt_one hx)
  apply HasSum.tsum_eq
  convert hh using 1
  funext e; ring

private theorem factor_split {p : ℕ} (hp : p.Prime) (hr : p%4 = 1) (k : ℕ) (hk : k ≠ 0) :
    factor p k =
      (k:ℝ)^2*((t p)^k*(1+(t p)^k)/(1-(t p)^k)^3)+
      2*k*((t p)^k/(1-(t p)^k)^2)+(1-(t p)^k)⁻¹ := by
  have hh := t_geometric hp
  have hnorm : ‖(t p)^k‖ < 1 := by rw [Real.norm_eq_abs,abs_of_pos (pow_pos hh.1 _)]; exact pow_lt_one₀ hh.1.le hh.2 (by omega)
  simpa only [factor,localCount,hr,↓reduceIte,Nat.cast_add,Nat.cast_mul,Nat.cast_one,mul_comm (k:ℝ)]
    using quadratic_series k ((t p)^k) hnorm

private theorem factor_unweighted {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0)
    (h : ∀ e : ℕ, localCount p (e*k) = 1) : factor p k = (1-(t p)^k)⁻¹ := by
  have hh := t_geometric hp
  simp only [factor,h,Nat.cast_one,one_pow,one_mul]
  apply tsum_geometric_of_norm_lt_one; rw [Real.norm_eq_abs,abs_of_pos (pow_pos hh.1 _)]
  exact pow_lt_one₀ hh.1.le hh.2 (by omega)

private theorem factor_inert {p : ℕ} (hp : p.Prime) (hr : p%4 = 3) : factor p 1 = (1-t p^2)⁻¹ := by
  have hi : Function.Injective (fun k : ℕ ↦ 2*k) := fun _ _ h ↦ by dsimp at h; omega
  unfold factor; rw [← hi.tsum_eq]
  · have hh := t_geometric hp
    have he (c : ℕ) : ¬Odd (2*c) := by rw [Nat.odd_iff]; omega
    simp [localCount,hr,pow_mul,he]
    exact tsum_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; nlinarith [hh.1,hh.2,mul_pos hh.1 (sub_pos.mpr hh.2)])
  · intro e he
    by_contra hn
    have ho : Odd e := by rw [Nat.odd_iff]; by_contra! h; exact hn ⟨e/2,by dsimp; omega⟩
    exact he (by simp [localCount,hr,ho])

private theorem t_two : t 2 = b^2 := by
  unfold t b; rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num

theorem t_sq (n : ℕ) : t n^2 = (n:ℝ)^(-(3:ℝ)) := by
  unfold t; rw [← Real.rpow_mul_natCast (by positivity)]; norm_num

def ramified (p : Nat.Primes) : ℝ := if p.val = 2 then 1+b^2 else 1

/-- Prime-by-prime identity for the full energy S. -/
theorem full_local (p : Nat.Primes) :
    (factor p 1 * (1-(p.val:ℝ)^(-(3:ℝ)))⁻¹) * ramified p =
      ((1-t p)⁻¹*(1-t p)⁻¹) * ((1-chi p*t p)⁻¹*(1-chi p*t p)⁻¹) := by
  have hh := t_geometric p.property
  have hd : 1-t p ≠ 0 := by linarith [hh.2]
  have hplus : 1+t p ≠ 0 := by linarith [hh.1]
  have hsq : 1-t p^2 ≠ 0 := by nlinarith [mul_pos hh.1 (sub_pos.mpr hh.2),hh.2]
  rw [← t_sq]
  by_cases h₂ : p.val = 2
  · have hg := factor_unweighted (p := p.val) (k := 1) p.property (by decide)
      (fun e ↦ by simp [localCount,h₂])
    have hc : chi p = 0 := by simp [chi,h₂]
    have hb' : b^2 = t p := by rw [h₂,t_two]
    rw [hg,hc,ramified,ite_eq_left h₂,hb']
    simp only [pow_one,zero_mul,sub_zero,inv_one,mul_one]
    field_simp [hd,hsq]; ring
  · have hodd := p.property.eq_two_or_odd.resolve_left h₂
    have hc := ZMod.χ₄_nat_eq_if_mod_four p.val
    by_cases hr : p.val%4 = 1
    · have hχ : chi p = 1 := by simp [chi,hc,hodd,hr]
      rw [factor_split p.property hr 1 (by decide),hχ,ramified,ite_eq_right h₂]
      norm_num only [Nat.cast_one,one_pow,pow_one,one_mul,mul_one]
      field_simp [hd,hsq]; ring
    · have hr' : p.val%4 = 3 := by omega
      have hχ : chi p = -1 := by simp [chi,hc,hodd,hr]
      rw [factor_inert p.property hr',hχ,ramified,ite_eq_right h₂]
      simp only [mul_one,neg_one_mul,sub_neg_eq_add]
      field_simp [hd,hsq,hplus]; ring

/-- Prime-by-prime identity for the square-index energy A. -/
theorem square_local (p : Nat.Primes) :
    factor p 2 = (1-(p.val:ℝ)^(-(3:ℝ)))⁻¹ * (1+splitExcess p) := by
  have hh := t_geometric p.property
  have hd : 1-t p^2 ≠ 0 := by nlinarith [mul_pos hh.1 (sub_pos.mpr hh.2),hh.2]
  rw [← t_sq]
  by_cases hr : p.val%4 = 1
  · have hpos : (0:ℝ) < p.val := by exact_mod_cast p.property.pos
    have h5 : 5 ≤ p.val := by have := p.property.two_le; omega
    have hbig : 1 < (p.val:ℝ)^3 := one_lt_pow₀ (by exact_mod_cast (show 1 < p.val by omega)) (by decide)
    have hsub : (p.val:ℝ)^3-1 ≠ 0 := by linarith
    have hy : t p^2 = ((p.val:ℝ)^3)⁻¹ := by rw [t_sq,Real.rpow_neg hpos.le]; simp
    rw [factor_split p.property hr 2 (by decide),splitExcess,ite_eq_left ⟨hr,p.property⟩]
    rw [hy] at hd ⊢
    norm_num only [Nat.cast_ofNat,Nat.reducePow]
    field_simp [hsub,hd,hpos.ne']; ring
  · rw [factor_unweighted p.property (by decide : 2 ≠ 0)
      (fun e ↦ by simp [localCount,hr,parity_simps]),splitExcess,ite_eq_right (by simp [hr])]
    ring

end CommonPrime.Euler
