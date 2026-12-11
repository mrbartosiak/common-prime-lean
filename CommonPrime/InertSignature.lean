module

public import CommonPrime.SplitPrime
public import CommonPrime.Fourier

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset

/-- Inert primes occurring with odd valuation, before taking their product. -/
def inertFactors (a : ℕ) := a.primeFactors.filter fun p ↦ p % 4 = 3 ∧ Odd (a.factorization p)

/-- The integer signature ι(a) of Theorem 3, including the empty product. -/
def inertSignature (a : ℕ) := ∏ p ∈ inertFactors a, p

theorem mem_inertFactors {p a : ℕ} :
    p ∈ inertFactors a ↔ p % 4 = 3 ∧ Odd (a.factorization p) := by
  rw [inertFactors, Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨?_,h⟩⟩
  change p ∈ a.factorization.support
  exact Finsupp.mem_support_iff.mpr (by have := Nat.odd_iff.mp h.2; omega)

theorem inertSignature_eq_iff {a b : ℕ} :
    inertSignature a = inertSignature b ↔
      ∀ p, p % 4 = 3 → a.factorization p % 2 = b.factorization p % 2 := by
  have recover (n : ℕ) : (inertSignature n).primeFactors = inertFactors n :=
    Nat.primeFactors_prod fun _ h ↦ Nat.prime_of_mem_primeFactors (mem_filter.mp h).1
  constructor
  · intro h p hp
    have he := (recover a).symm.trans ((congrArg Nat.primeFactors h).trans (recover b))
    have hm : p ∈ inertFactors a ↔ p ∈ inertFactors b := by rw [he]
    simp only [mem_inertFactors,hp,true_and,Nat.odd_iff] at hm
    omega
  · intro h
    have he : inertFactors a = inertFactors b := by
      ext p
      simp only [mem_inertFactors,Nat.odd_iff]
      by_cases hp : p % 4 = 3 <;> simp [hp, h p]
    simp only [inertSignature,he]

theorem represented_iff_even_inert {n : ℕ} (hn : n ≠ 0) :
    r₂ n ≠ 0 ↔ ∀ p, p % 4 = 3 → n.factorization p % 2 = 0 := by
  rw [r₂_factorization n hn, Nat.mul_ne_zero_iff, Finsupp.prod_ne_zero_iff]
  norm_num1
  rw [true_and]
  constructor
  · intro h p hp
    by_contra! ho
    have odd : Odd (n.factorization p) := Nat.odd_iff.mpr (by omega)
    have hm : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr (by omega)
    exact h p hm (by simp [localCount,hp,odd])
  · intro h p _
    by_cases hp : p % 4 = 3
    · have he : ¬ Odd (n.factorization p) := by rw [Nat.odd_iff,h p hp]; decide
      simp [localCount,hp,he]
    · by_cases h₁ : p % 4 = 1 <;> simp [localCount,hp,h₁]

theorem signature_radical_of_represented {a n : ℕ} (ha : a ≠ 0) (hn : n ≠ 0)
    (hr : r₂ n ≠ 0) : inertSignature (radical (a*n)) = inertSignature a := by
  apply inertSignature_eq_iff.mpr
  intro p hp
  have spec := (parts_spec (a*n)).1
  have hNZ : harmonic (a*n)^2 * radical (a*n) ≠ 0 := by rw [spec]; exact mul_ne_zero ha hn
  have eq := congrArg (fun m : ℕ ↦ m.factorization p) spec
  simp only [Nat.factorization_mul (left_ne_zero_of_mul hNZ) (right_ne_zero_of_mul hNZ),
    Nat.factorization_pow,Nat.factorization_mul ha hn,Finsupp.add_apply,Finsupp.smul_apply,
    smul_eq_mul] at eq
  have he := (represented_iff_even_inert hn).mp hr p hp
  omega

/-- A common represented nonsquare frequency. If the lcm is a square, doubling
both original norms preserves their representation counts and breaks squareness. -/
theorem equal_signature_witness {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hs : inertSignature a = inertSignature b) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r₂ m ≠ 0 ∧ r₂ n ≠ 0 ∧
      a*m = b*n ∧ ¬ IsSquare (a*m) := by
  let L := Nat.lcm a b
  have hL : L ≠ 0 := Nat.lcm_ne_zero ha.ne' hb.ne'
  have qa : a*(L/a) = L := Nat.mul_div_cancel' (Nat.dvd_lcm_left a b)
  have qb : b*(L/b) = L := Nat.mul_div_cancel' (Nat.dvd_lcm_right a b)
  have na : L/a ≠ 0 := right_ne_zero_of_mul (qa ▸ hL)
  have nb : L/b ≠ 0 := right_ne_zero_of_mul (qb ▸ hL)
  have rep (x : ℕ) (hx : x ∣ L) (hx' : L/x ≠ 0) (hxe : x = a ∨ x = b) : r₂ (L/x) ≠ 0 := by
    apply (represented_iff_even_inert hx').mpr
    intro p hp
    have hpar := inertSignature_eq_iff.mp hs p hp
    rw [Nat.factorization_div hx,Finsupp.tsub_apply]
    change ((a.lcm b).factorization p - x.factorization p) % 2 = 0
    rw [Nat.factorization_lcm ha.ne' hb.ne',Finsupp.sup_apply]
    rcases hxe with rfl | rfl <;> omega
  have ra := rep a (Nat.dvd_lcm_left a b) na (Or.inl rfl)
  have rb := rep b (Nat.dvd_lcm_right a b) nb (Or.inr rfl)
  by_cases sqL : IsSquare L
  · have ns : ¬ IsSquare (2*L) := by
      intro hh
      have h := Nat.isSquare_iff_even_factorization.mp hh 2 Nat.prime_two
      have e := Nat.isSquare_iff_even_factorization.mp sqL 2 Nat.prime_two
      rw [Nat.factorization_mul (by decide : 2 ≠ 0) hL,Finsupp.add_apply] at h
      simp [Nat.prime_two.factorization_self, Nat.even_iff] at h e
      omega
    refine ⟨2*(L/a),2*(L/b),by omega,by omega,by simpa only [r₂_double] using ra,
      by simpa only [r₂_double] using rb,?_,?_⟩
    · rw [mul_left_comm a, mul_left_comm b,qa,qb]
    · rwa [mul_left_comm a,qa]
  · exact ⟨L/a,L/b,Nat.pos_of_ne_zero na,Nat.pos_of_ne_zero nb,ra,rb,
      qa.trans qb.symm,qa.symm ▸ sqL⟩

end CommonPrime
