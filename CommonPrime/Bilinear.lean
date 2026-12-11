module

public import CommonPrime.Geometric

@[expose] public section
noncomputable section
namespace CommonPrime
namespace PrimeSum
open Finset

/-- Product cutoffs are allowed to truncate each column at a different
integer. The overlap of two column supports is again a single interval. -/
def column (θ : ℝ) (b : ℕ → ℂ) (stop : ℕ → ℕ) (n v : ℕ) : ℂ :=
  if v < stop n then b n * osc (v*((n:ℝ)*θ)) else 0

private theorem column_pair (θ : ℝ) (b : ℕ → ℂ) (stop : ℕ → ℕ) (m n l r : ℕ) :
    ∑ v ∈ Ico l r, column θ b stop m v*star (column θ b stop n v) =
      (b m*star (b n))*∑ v ∈ Ico l (min r (min (stop m) (stop n))),
        osc (v*(((m:ℝ)-n)*θ)) := by
  have he : Ico l (min r (min (stop m) (stop n))) =
      (Ico l r).filter (fun v ↦ v < stop m ∧ v < stop n) := by ext v; simp [and_assoc]
  rw [he,mul_sum,sum_filter]
  apply sum_congr rfl; intro v _
  by_cases hm : v < stop m <;> by_cases hn : v < stop n
  all_goals simp only [column,hm,hn,true_and,false_and,↓reduceIte,star_zero,mul_zero,zero_mul]
  rw [star_mul,← osc_neg,sub_mul,mul_sub,sub_eq_add_neg,osc_add]
  ring

private theorem gram_majorant (V s : Finset ℕ) (f : ℕ → ℕ → ℂ) :
    ∑ v ∈ V, ‖∑ n ∈ s, f n v‖^2 ≤
      ∑ p ∈ s ×ˢ s, ‖∑ v ∈ V, f p.1 v*star (f p.2 v)‖ := by
  have he : (∑ v ∈ V, ((‖∑ n ∈ s, f n v‖^2:ℝ):ℂ)) =
      ∑ p ∈ s ×ˢ s, ∑ v ∈ V, f p.1 v * star (f p.2 v) := by
    rw [sum_comm]; apply sum_congr rfl; intro v _
    rw [Complex.ofReal_pow,← Complex.mul_conj']
    change (∑ m ∈ s, f m v)*((starRingEnd ℂ) (∑ n ∈ s, f n v)) = _
    rw [map_sum,sum_mul,sum_product]; apply sum_congr rfl; intro m _; rw [mul_sum]; rfl
  calc
    _ = ‖∑ v ∈ V, ((‖∑ n ∈ s, f n v‖^2:ℝ):ℂ)‖ := by
      rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    _ ≤ _ := he ▸ norm_sum_le _ _

/-- A short column block in a bilinear sum. D bounds the norm of every
off-diagonal interval sum, with no restriction on the location of that interval. -/
theorem bilinear_block (l r : ℕ) (s : Finset ℕ) (θ : ℝ) (a b : ℕ → ℂ) (stop : ℕ → ℕ)
    (D : ℝ) (hD : 0 ≤ D) (h : ∀ m ∈ s, ∀ n ∈ s, m ≠ n → ∀ u v : ℕ,
      ‖∑ i ∈ Ico u v, osc (i*(((m:ℝ)-n)*θ))‖ ≤ D) :
    ‖∑ v ∈ Ico l r, a v*(∑ n ∈ s, column θ b stop n v)‖^2 ≤
      (∑ v ∈ Ico l r, ‖a v‖^2)*(((Ico l r).card:ℝ)*(∑ n ∈ s, ‖b n‖^2) + D*(∑ n ∈ s, ‖b n‖)^2) := by
  let V := Ico l r
  let f := column θ b stop
  let P := s ×ˢ s
  let w := fun p : ℕ × ℕ ↦ ‖b p.1‖*‖b p.2‖
  let e := fun p : ℕ × ℕ ↦ ‖∑ v ∈ V, f p.1 v*star (f p.2 v)‖
  have hw (p : ℕ × ℕ) : 0 ≤ w p := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have he (m n : ℕ) : e (m,n) = w (m,n)*‖∑ v ∈ Ico l (min r (min (stop m) (stop n))),
      osc (v*(((m:ℝ)-n)*θ))‖ := by change ‖_‖ = _; dsimp only [e,f,V,w]; rw [column_pair,norm_mul,norm_mul,norm_star]
  have diag : ∑ p ∈ s.diag, e p ≤ (V.card:ℝ)*∑ n ∈ s, ‖b n‖^2 := by
    rw [sum_diag,mul_sum]; apply sum_le_sum; intro n _
    rw [he]
    have hcard : (Ico l (min r (min (stop n) (stop n)))).card ≤ V.card := card_le_card (Ico_subset_Ico le_rfl (min_le_left ..))
    have hg : ‖∑ v ∈ Ico l (min r (min (stop n) (stop n))), osc (v*(((n:ℝ)-n)*θ))‖ ≤ V.card := by
      apply (norm_sum_le ..).trans; simp only [osc_norm,sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hcard
    calc
      _ ≤ w (n,n)*V.card := mul_le_mul_of_nonneg_left hg (hw _)
      _ = _ := by dsimp [w]; ring
  have off : ∑ p ∈ P with p.1 ≠ p.2, e p ≤ D*(∑ n ∈ s, ‖b n‖)^2 := by
    calc
      _ ≤ ∑ p ∈ P with p.1 ≠ p.2, w p*D := by
        apply sum_le_sum; rintro ⟨m,n⟩ hp
        obtain ⟨hp,hmn⟩ := mem_filter.mp hp; obtain ⟨hm,hn⟩ := mem_product.mp hp
        rw [he]; exact mul_le_mul_of_nonneg_left (h _ hm _ hn hmn _ _) (hw _)
      _ ≤ ∑ p ∈ P, w p*D := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun p _ _ ↦ mul_nonneg (hw p) hD)
      _ = _ := by rw [← sum_mul,mul_comm]; congr 1; simp only [P,w,sum_product,sq,mul_sum,sum_mul]; exact sum_comm
  have split := sum_filter_add_sum_filter_not P (fun p ↦ p.1 ≠ p.2) e
  have hd : P.filter (fun p ↦ ¬ p.1 ≠ p.2) = s.diag := by ext p; simp [P,Finset.mem_diag]; aesop
  rw [hd] at split
  have hg := gram_majorant V s f
  change _ ≤ ∑ p ∈ P, e p at hg
  have hen : (∑ v ∈ V, ‖∑ n ∈ s, f n v‖^2) ≤ (V.card:ℝ)*(∑ n ∈ s, ‖b n‖^2)+D*(∑ n ∈ s, ‖b n‖)^2 := by linarith
  have hn := norm_sum_le V (fun v ↦ a v*∑ n ∈ s, f n v)
  simp_rw [norm_mul] at hn
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  exact (sum_mul_sq_le_sq_mul_sq V (fun v ↦ ‖a v‖) (fun v ↦ ‖∑ n ∈ s, f n v‖)).trans
    (mul_le_mul_of_nonneg_left hen (sum_nonneg fun _ _ ↦ sq_nonneg _))

end PrimeSum
end CommonPrime
