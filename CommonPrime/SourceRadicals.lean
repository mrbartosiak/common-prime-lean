module

public import CommonPrime.QuantitativeTails
public import CommonPrime.InertSignature

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset

theorem radical_valuation {n : ℕ} (hn : 0 < n) (p : ℕ) :
    (radical n).factorization p = n.factorization p % 2 := by
  obtain ⟨eq,sf,_⟩ := parts_spec n
  have hnz : harmonic n ^ 2 * radical n ≠ 0 := by rw [eq]; exact hn.ne'
  have he := congrArg (fun x : ℕ ↦ x.factorization p) eq
  simp only [Nat.factorization_mul (left_ne_zero_of_mul hnz) sf.ne_zero,Nat.factorization_pow,
    Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at he
  have h := sf.natFactorization_le_one p
  omega

theorem radical_squarefree {n : ℕ} (hs : Squarefree n) : radical n = n := by
  apply Nat.eq_of_factorization_eq (parts_spec n).2.1.ne_zero hs.ne_zero
  intro p
  rw [radical_valuation (Nat.pos_of_ne_zero hs.ne_zero)]
  exact Nat.mod_eq_of_lt (by have := hs.natFactorization_le_one p; omega)

theorem scale_radical_injective {a m n : ℕ} (ha : 0 < a) (hm : 0 < m) (hn : 0 < n)
    (h : radical (a*m) = radical (a*n)) : radical m = radical n := by
  apply Nat.eq_of_factorization_eq (parts_spec m).2.1.ne_zero (parts_spec n).2.1.ne_zero
  intro p
  have he := congrArg (fun x : ℕ ↦ x.factorization p) h
  simp only [radical_valuation (Nat.mul_pos ha hm),radical_valuation (Nat.mul_pos ha hn),
    Nat.factorization_mul ha.ne' hn.ne',Nat.factorization_mul ha.ne' hm.ne',Finsupp.add_apply] at he
  rw [radical_valuation hm,radical_valuation hn]
  omega

/-- All other occurrences of the selected prime source q in the original
series have original norm q times a square. -/
theorem prime_source_norm {a n q : ℕ} (ha : 0 < a) (hn : 0 < n) (hq : q.Prime)
    (h : radical (a*n) = radical (a*q)) : n = q*(harmonic n)^2 := by
  have hr := scale_radical_injective ha hn hq.pos h
  rw [radical_squarefree hq.squarefree] at hr
  rw [mul_comm q,← hr]
  exact (parts_spec n).1.symm

theorem fresh_prime_radical {a q : ℕ} (ha : 0 < a) (hq : q.Prime) (hqa : a < q) :
    1 < radical (a*q) := by
  have he := radical_valuation (Nat.mul_pos ha hq.pos) q
  rw [Nat.factorization_mul ha.ne' hq.ne_zero,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_lt hqa,hq.factorization_self] at he
  have hh := (parts_spec (a*q)).2.1.ne_zero
  by_contra! h
  have hr : radical (a*q) = 1 := by omega
  simp [hr] at he

theorem fresh_prime_labels_injective {a : ℕ} (ha : 0 < a) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (h : radical (a*p) = radical (a*q)) : p = q := by
  simpa only [radical_squarefree hp.squarefree,radical_squarefree hq.squarefree] using
    scale_radical_injective ha hp.pos hq.pos h

/-- Total absolute weight of a complete prime block, uniformly in the
finite prefix and in the scale. The positive power margin in the exponent
suffices for the characteristic-function argument. -/
theorem prime_block_mass : ∃ C : ℝ, 0 ≤ C ∧ ∀ a q H : ℕ, 0 < a → q.Prime →
    ∑ n ∈ (Ioc 0 H).filter (fun n ↦ radical (a*n) = radical (a*q)), weight n ≤
      C*(q:ℝ)^(-(23/32:ℝ)) := by
  obtain ⟨C,hC,h⟩ := weight_bound_joint
  let f (k : ℕ) := (k:ℝ)^(-(23/16:ℝ))
  have hs : Summable f := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨C*(∑' k, f k),mul_nonneg hC (tsum_nonneg fun k ↦ by dsimp [f]; positivity),?_⟩
  intro a q H ha hq
  let S := (Ioc 0 H).filter (fun n ↦ radical (a*n) = radical (a*q))
  have source (n : ℕ) (hn : n ∈ S) : n = q*(harmonic n)^2 :=
    prime_source_norm ha (mem_Ioc.mp (mem_filter.mp hn).1).1 hq (mem_filter.mp hn).2
  have hinj : Set.InjOn harmonic (S : Set ℕ) := by
    intro m hm n hn he; rw [source m hm,source n hn,he]
  have hw (n : ℕ) (hn : n ∈ S) : weight n ≤ (C*(q:ℝ)^(-(23/32:ℝ)))*f (harmonic n) := by
    apply (h n).trans_eq
    conv_lhs => rw [source n hn]
    rw [Nat.cast_mul,Nat.cast_pow,Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast_mul (by positivity)]
    norm_num [f,mul_assoc]
  apply (sum_le_sum hw).trans
  rw [← mul_sum,← sum_image hinj]
  have hh := hs.sum_le_tsum (S.image harmonic) (fun k _ ↦ by dsimp [f]; positivity)
  calc
    _ ≤ (C*(q:ℝ)^(-(23/32:ℝ)))*(∑' k, f k) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end CommonPrime
