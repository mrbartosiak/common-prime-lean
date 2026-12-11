module

public import CommonPrime.Vaughan
public import CommonPrime.Abel

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open ArithmeticFunction Finset
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

def expPrefix (N : ℕ) (f : ArithmeticFunction ℝ) (θ : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 N, (f n:ℂ)*osc (n*θ)

/-- Dirichlet convolution written as a hyperbolically truncated bilinear sum. -/
theorem convolution_prefix (N : ℕ) (f g : ArithmeticFunction ℝ) (θ : ℝ) :
    expPrefix N (f*g) θ = ∑ m ∈ Ioc 0 N, (f m:ℂ)*∑ n ∈ Ioc 0 (N/m),
      (g n:ℂ)*osc (n*(m*θ)) := by
  let S := Ioc 0 N
  let w (p : ℕ × ℕ) := (f p.1:ℂ)*(g p.2:ℂ)*osc ((p.1*p.2:ℕ)*θ)
  let prodN (p : ℕ × ℕ) := p.1*p.2
  have he (k : ℕ) (hk : k ∈ S) : ((f*g) k:ℂ)*osc (k*θ) =
      ∑ p ∈ (S ×ˢ S).filter (fun p ↦ prodN p=k), w p := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
    rw [ArithmeticFunction.mul_apply,Complex.ofReal_sum,sum_mul,Nat.divisorsAntidiagonal_eq_prod_filter_of_le hl.ne' hu]
    apply sum_congr rfl; intro p hp
    have hh := (mem_filter.mp hp).2
    dsimp only [w]; rw [hh,Complex.ofReal_mul]
  have H := sum_fiberwise_eq_sum_filter (S ×ˢ S) S prodN w
  unfold expPrefix
  change (∑ k ∈ S, _) = _
  rw [sum_congr rfl he,H,sum_filter,sum_product]
  apply sum_congr rfl; intro m hm
  obtain ⟨hm0,hmN⟩ := mem_Ioc.mp hm
  have eqs : Ioc 0 (N/m) = S.filter (fun n ↦ prodN (m,n) ∈ S) := by
    ext n; simp only [S,mem_filter,mem_Ioc,prodN]; constructor
    · rintro ⟨hn,h⟩; exact ⟨⟨hn,h.trans (Nat.div_le_self ..)⟩,Nat.mul_pos hm0 hn,
        by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm0).mp h⟩
    · rintro ⟨⟨hn,_⟩,_,h⟩; exact ⟨hn,(Nat.le_div_iff_mul_le hm0).mpr (by rwa [mul_comm])⟩
  rw [eqs,mul_sum,sum_filter]
  apply sum_congr rfl; intro n _
  split_ifs
  · dsimp [w]; push_cast
    rw [show (m:ℝ)*n*θ = n*(m*θ) by ring,mul_assoc]
  · rfl

theorem expPrefix_add (N : ℕ) (f g : ArithmeticFunction ℝ) (θ : ℝ) :
    expPrefix N (f+g) θ = expPrefix N f θ+expPrefix N g θ := by
  simp [expPrefix,add_mul,sum_add_distrib]

theorem expPrefix_sub (N : ℕ) (f g : ArithmeticFunction ℝ) (θ : ℝ) :
    expPrefix N (f-g) θ = expPrefix N f θ-expPrefix N g θ := by
  unfold expPrefix; rw [← sum_sub_distrib]; apply sum_congr rfl; intro n _
  change (((f n-g n:ℝ):ℂ))*_ = _
  rw [Complex.ofReal_sub,sub_mul]

/-- The two Type I sums follow from a uniform bound for all harmonic
intervals. No primality or coprimality hypotheses enter this step. -/
theorem typeI_exp_bound (N H : ℕ) (f g : ArithmeticFunction ℝ) (θ : ℝ) {A C : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hf : ∀ m ≤ N, ‖(f m:ℂ)‖ ≤ A)
    (hs : ∀ m, H < m → f m=0)
    (hg : ∀ m ∈ Ioc 0 (min H N),
      ‖∑ n ∈ Ioc 0 (N/m), (g n:ℂ)*osc (n*(m*θ))‖ ≤ C*(m:ℝ)^3) :
    ‖expPrefix N (f*g) θ‖ ≤ A*C*(H:ℝ)^4 := by
  rw [convolution_prefix]
  let S := Ioc 0 (min H N)
  have he : S ⊆ Ioc 0 N := Ioc_subset_Ioc le_rfl (min_le_right ..)
  rw [← sum_subset he (f := fun m ↦ (f m:ℂ)*∑ n ∈ Ioc 0 (N/m), (g n:ℂ)*osc (n*(m*θ))) (by
    intro m hm hx
    have h : H < m := by have := mem_Ioc.mp hm; change m ∉ Ioc 0 (min H N) at hx; simp only [mem_Ioc] at hx; omega
    rw [hs _ h]; simp)]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ S, A*(C*(H:ℝ)^3) := by
      apply sum_le_sum; intro m hm
      obtain ⟨_,hh⟩ := mem_Ioc.mp hm
      rw [norm_mul]
      apply mul_le_mul (hf _ (hh.trans (min_le_right ..))) _ (norm_nonneg _) hA
      apply (hg m hm).trans; gcongr; exact_mod_cast hh.trans (min_le_left ..)
    _ = (S.card:ℝ)*(A*(C*(H:ℝ)^3)) := by simp
    _ ≤ (H:ℝ)*(A*(C*(H:ℝ)^3)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      dsimp [S]; rw [Nat.card_Ioc,Nat.sub_zero]; exact_mod_cast min_le_left H N
    _ = _ := by ring

end CommonPrime.PrimeSum
