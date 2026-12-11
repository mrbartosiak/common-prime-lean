module

public import CommonPrime.Boundary
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset
abbrev GaussianFiber (n : ℕ) := {z : GaussianInt // z.norm = (n:ℤ)}

def gaussianFiberEquiv (n : ℕ) : Rep n ≃ GaussianFiber n where
  toFun z := ⟨⟨z.val.1,z.val.2⟩,by simpa [Zsqrtd.norm,sq] using z.property⟩
  invFun z := ⟨(z.val.re,z.val.im),by simpa [Zsqrtd.norm,sq] using z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Finite (GaussianFiber n) := Finite.of_equiv _ (gaussianFiberEquiv n)

private theorem norm_prime {w : GaussianInt} {p : ℕ} (hw : w.norm = (p:ℤ)) (hp : p.Prime) :
    Prime w := by
  apply irreducible_iff_prime.mp
  rw [irreducible_iff]
  have hN : w.norm.natAbs = p := by simp [hw]
  refine ⟨fun h ↦ hp.ne_one (hN ▸ Zsqrtd.norm_eq_one_iff.mpr h),?_⟩
  intro u v huv
  rw [huv,Zsqrtd.norm_mul,Int.natAbs_mul] at hN
  rcases (Nat.dvd_prime hp).mp (show u.norm.natAbs ∣ p from ⟨_,hN.symm⟩) with h | h
  · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp h)
  · apply Or.inr; apply Zsqrtd.norm_eq_one_iff.mp
    rw [h] at hN
    exact Nat.eq_of_mul_eq_mul_left hp.pos (hN.trans (Nat.mul_one p).symm)

theorem split_gaussian (p : ℕ) (hp : p.Prime) (hr : p%4 = 1) :
    ∃ w : GaussianInt, w.norm = (p:ℤ) ∧ Prime w ∧ ¬w ∣ star w := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,t,hst⟩ := GaussianInt.sq_add_sq_of_nat_prime_of_not_irreducible p
    (fun h ↦ by have hh := (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mp
                  (irreducible_iff_prime.mp h); omega)
  let w : GaussianInt := ⟨s,t⟩
  have hw : w.norm = (p:ℤ) := by
    change ((⟨(s:ℤ),(t:ℤ)⟩ : GaussianInt)).norm = _
    simpa [Zsqrtd.norm,sq] using (show (s:ℤ)^2+(t:ℤ)^2=p by exact_mod_cast hst)
  refine ⟨w,hw,norm_prime hw hp,?_⟩
  intro h
  have hd : w ∣ ((2*s:ℕ):GaussianInt) := by
    have hh := dvd_add (dvd_refl w) h
    convert hh using 1
    ext <;> simp [w]; ring
  obtain ⟨k,hk⟩ := hd
  have hn := congrArg (fun z : GaussianInt ↦ z.norm.natAbs) hk
  simp only [Zsqrtd.norm_natCast,Int.natAbs_mul,Int.natAbs_natCast,Zsqrtd.norm_mul,hw] at hn
  have hpd : p ∣ 2*s := (hp.dvd_mul.mp (show p ∣ (2*s)*(2*s) from ⟨_,hn⟩)).elim id id
  have hs : p ∣ s := (hp.dvd_mul.mp hpd).resolve_left (fun h ↦ by
    have hh := Nat.le_of_dvd (by decide : 0 < 2) h; have := hp.one_lt; omega)
  have hsmall : s < p := by nlinarith [hp.one_lt,sq_nonneg (t:ℤ),Nat.le_self_pow (by decide : 2 ≠ 0) s]
  have hz : s = 0 := by
    by_contra! h
    exact (not_le_of_gt hsmall) (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hs)
  rw [hz] at hst
  simp only [zero_pow (by decide : 2 ≠ 0),zero_add] at hst
  exact hp.not_isSquare ⟨t,by simpa [sq] using hst.symm⟩

private def shell (n : ℕ) : Finset GaussianInt := by
  classical
  letI := Fintype.ofFinite (GaussianFiber n)
  exact univ.map (Function.Embedding.subtype (fun z : GaussianInt ↦ z.norm = (n:ℤ)))

private theorem mem_shell {n : ℕ} {z : GaussianInt} : z ∈ shell n ↔ z.norm = (n:ℤ) := by
  classical
  unfold shell; simp

private theorem card_shell (n : ℕ) : (shell n).card = r₂ n := by
  classical
  unfold shell; simp only [card_map,card_univ,← Nat.card_eq_fintype_card]
  exact Nat.card_congr (gaussianFiberEquiv n).symm

private def multiples (w : GaussianInt) (n : ℕ) := (shell n).image (w * ·)

private theorem card_multiples {w : GaussianInt} (hw : w ≠ 0) (n : ℕ) :
    (multiples w n).card = r₂ n := (card_image_of_injective _ (mul_right_injective₀ hw)).trans (card_shell n)

private theorem mem_multiples {w z : GaussianInt} {p n : ℕ} (hw : w.norm = (p:ℤ)) (hp : p ≠ 0) :
    z ∈ multiples w n ↔ w ∣ z ∧ z.norm = (p:ℤ)*n := by
  constructor
  · intro h; obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    exact ⟨dvd_mul_right _ _,by rw [Zsqrtd.norm_mul,hw,mem_shell.mp hk]⟩
  · rintro ⟨⟨k,rfl⟩,hk⟩
    rw [Zsqrtd.norm_mul,hw] at hk
    exact mem_image.mpr ⟨k,mem_shell.mpr (mul_left_cancel₀ (by exact_mod_cast hp) hk),rfl⟩

private theorem split_union {w : GaussianInt} {p : ℕ} (hw : w.norm = (p:ℤ)) (h : Prime w)
    (hp : p.Prime) (n : ℕ) : shell (p*n) = multiples w n ∪ multiples (star w) n := by
  have hc : (star w).norm = (p:ℤ) := by simpa using hw
  ext z
  rw [mem_shell,mem_union,mem_multiples hw hp.ne_zero,mem_multiples hc hp.ne_zero,Nat.cast_mul]
  constructor
  · intro hz
    have hw' : w * star w = (p:GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj,hw]; simp
    have hz' : w ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj,hz]; push_cast; rw [← hw']; exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
    rcases h.dvd_or_dvd hz' with hh | ⟨k,hk⟩
    · exact Or.inl ⟨hh,hz⟩
    · exact Or.inr ⟨⟨star k,by simpa [mul_comm] using congrArg star hk⟩,hz⟩
  · rintro (h|h) <;> exact h.2

private theorem split_inter {w z : GaussianInt} {p n : ℕ} (hw : w.norm = (p:ℤ))
    (h : Prime w) (hc : ¬w ∣ star w) (hp : p.Prime) :
    z ∈ multiples w n ∩ multiples (star w) n ↔ (p:GaussianInt) ∣ z ∧ z.norm = (p:ℤ)*n := by
  have hw' : w * star w = (p:GaussianInt) := by rw [← Zsqrtd.norm_eq_mul_conj,hw]; simp
  rw [mem_inter,mem_multiples hw hp.ne_zero,mem_multiples (show (star w).norm = (p:ℤ) by simpa using hw) hp.ne_zero]
  constructor
  · rintro ⟨⟨hd,hz⟩,⟨k,rfl⟩,_⟩
    obtain ⟨c,hc'⟩ := (h.dvd_or_dvd hd).resolve_left hc
    exact ⟨⟨c,by rw [← hw',hc']; ring⟩,hz⟩
  · rintro ⟨⟨k,rfl⟩,hz⟩
    exact ⟨⟨dvd_mul_of_dvd_left (hw' ▸ dvd_mul_right w (star w)) _,hz⟩,
      dvd_mul_of_dvd_left (hw' ▸ dvd_mul_left (star w) w) _,hz⟩

/-- At split primes away from n, the two Gaussian branches are disjoint. -/
theorem r₂_split_coprime (p n : ℕ) (hp : p.Prime) (hr : p%4 = 1) (hn : ¬p ∣ n) :
    r₂ (p*n) = 2*r₂ n := by
  obtain ⟨w,hw,h,hc⟩ := split_gaussian p hp hr
  have hi : multiples w n ∩ multiples (star w) n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨⟨k,rfl⟩,hnorm⟩ := (split_inter hw h hc hp).mp hz
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_natCast,mul_assoc] at hnorm
    have eq := mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) hnorm
    exact hn (Int.natCast_dvd_natCast.mp ⟨k.norm,eq.symm⟩)
  have he := card_union_add_card_inter (multiples w n) (multiples (star w) n)
  rw [← split_union hw h hp n,hi,card_empty,add_zero,card_shell,card_multiples h.ne_zero,
    card_multiples (by simpa using h.ne_zero)] at he
  omega

/-- Second difference of the representation count on every split-prime ray. -/
theorem r₂_split_recurrence (p n : ℕ) (hp : p.Prime) (hr : p%4 = 1) :
    r₂ (p*(p*n)) + r₂ n = 2*r₂ (p*n) := by
  obtain ⟨w,hw,h,hc⟩ := split_gaussian p hp hr
  have hnorm : (p:GaussianInt).norm = ((p^2:ℕ):ℤ) := by simp [sq,Zsqrtd.norm_natCast]
  have hi : multiples w (p*n) ∩ multiples (star w) (p*n) = multiples (p:GaussianInt) n := by
    ext z
    rw [split_inter hw h hc hp,mem_multiples hnorm (pow_ne_zero _ hp.ne_zero)]
    push_cast; ring_nf
  have he := card_union_add_card_inter (multiples w (p*n)) (multiples (star w) (p*n))
  rw [← split_union hw h hp _,hi,card_shell,card_multiples h.ne_zero,
    card_multiples (w := star w) (by simpa using h.ne_zero),
    card_multiples (w := (p:GaussianInt)) (by exact_mod_cast hp.ne_zero)] at he
  omega

theorem r₂_split_power (p n k : ℕ) (hp : p.Prime) (hr : p%4 = 1) (hn : ¬p ∣ n) :
    r₂ (p^k*n) = (k+1)*r₂ n := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simpa [two_mul] using r₂_split_coprime p n hp hr hn
  | more k h₀ h₁ =>
    have he := r₂_split_recurrence p (p^k*n) hp hr
    simp only [pow_succ',mul_assoc] at h₁ ⊢
    rw [h₀,h₁] at he
    linear_combination he

theorem r₂_one : r₂ 1 = 4 := by
  let t : Finset GaussianInt := {⟨1,0⟩,⟨-1,0⟩,⟨0,1⟩,⟨0,-1⟩}
  have he : shell 1 = t := by
    ext z; rw [mem_shell]
    rcases z with ⟨x,y⟩
    change x*x - (-1)*y*y = (1:ℤ) ↔ _
    constructor
    · intro h
      have hx : -1 ≤ x ∧ x ≤ 1 := by constructor <;> nlinarith [sq_nonneg y,Int.le_self_sq x,Int.le_self_sq (-x)]
      have hy : -1 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x,Int.le_self_sq y,Int.le_self_sq (-y)]
      obtain ⟨h₁,h₂⟩ := hx; obtain ⟨h₃,h₄⟩ := hy
      interval_cases x <;> interval_cases y <;> norm_num at h <;> decide
    · intro h
      simp only [t,mem_insert,mem_singleton] at h
      rcases h with h|h|h|h <;> cases h <;> decide
  rw [← card_shell,he]; decide +kernel

theorem r₂_inert_coprime (p n : ℕ) (hp : p.Prime) (hr : p%4 = 3) (hn : ¬p ∣ n) :
    r₂ (p*n) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have he : shell (p*n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hh := mem_shell.mp hz
    have hd : (p:GaussianInt) ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj,hh]; push_cast; exact dvd_mul_right .. 
    have hz' : (p:GaussianInt) ∣ z := by
      rcases ((GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hr).dvd_or_dvd hd with h|⟨k,hk⟩
      · exact h
      · exact ⟨star k,by simpa [mul_comm] using congrArg star hk⟩
    obtain ⟨k,rfl⟩ := hz'
    rw [Zsqrtd.norm_mul,Zsqrtd.norm_natCast,Nat.cast_mul,mul_assoc] at hh
    exact hn (Int.natCast_dvd_natCast.mp ⟨k.norm,(mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p:ℤ) ≠ 0) hh).symm⟩)
  simp [← card_shell,he]

def localCount (p k : ℕ) := if p%4 = 1 then k+1 else if p%4 = 3 ∧ Odd k then 0 else 1

@[simp] theorem localCount_zero (p : ℕ) : localCount p 0 = 1 := by simp [localCount]

theorem r₂_prime_power_mul (p n k : ℕ) (hp : p.Prime) (hn : ¬p ∣ n) :
    r₂ (p^k*n) = localCount p k * r₂ n := by
  by_cases h₁ : p%4 = 1
  · simpa [localCount,h₁] using r₂_split_power p n k hp h₁ hn
  by_cases h₃ : p%4 = 3
  · induction k using Nat.twoStepInduction with
    | zero => simp
    | one => simp [localCount,h₃,r₂_inert_coprime p n hp h₃ hn]
    | more k ih _ =>
      rw [show p^(k+2)*n = (p^k*n)*p^2 by ring,inert_jump _ _ hp h₃,ih]
      simp [localCount,h₃,parity_simps]
  · have h₂ : p = 2 := hp.eq_two_or_odd.resolve_right (fun h ↦ by omega)
    subst p
    have h (k : ℕ) : r₂ (2^k*n) = r₂ n := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ',mul_assoc,r₂_double,ih]
    simp [localCount,h]

/-- Exact signed ordered count at every positive integer. -/
theorem r₂_factorization (n : ℕ) (hn : n ≠ 0) :
    r₂ n = 4*n.factorization.prod localCount := by
  induction n using Nat.recOnPrimePow with
  | zero => contradiction
  | one => simp [r₂_one]
  | prime_pow_mul n p k hp hpn hk ih =>
    have hc := (hp.coprime_iff_not_dvd.mpr hpn).pow_left k
    have hdis : Disjoint (p^k).factorization.support n.factorization.support := hc.disjoint_primeFactors
    rw [r₂_prime_power_mul p n k hp hpn,ih (right_ne_zero_of_mul hn),
      Nat.factorization_mul_of_coprime hc, Finsupp.prod_add_index_of_disjoint hdis,
      hp.factorization_pow,Finsupp.prod_single_index (localCount_zero p)]
    ring

end CommonPrime
