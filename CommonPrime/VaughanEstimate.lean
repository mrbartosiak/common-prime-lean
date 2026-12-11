module

public import CommonPrime.TypeII
public import CommonPrime.PhaseSpacing

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open ArithmeticFunction Finset
open scoped ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- An interval estimate for every positive harmonic of this phase. -/
def HarmonicBound (θ K : ℝ) : Prop := ∀ m : ℕ, 0 < m → ∀ l r : ℕ,
  ‖∑ v ∈ Ico l r, osc (v*(m*θ))‖ ≤ K*(m:ℝ)^3

private theorem differenced {θ K : ℝ} (hK : 0 ≤ K) (h : HarmonicBound θ K)
    {d m n : ℕ} (hmn : m ≠ n) (hm : m < n+d) (hn : n < m+d) (l r : ℕ) :
    ‖∑ v ∈ Ico l r, osc (v*(((m:ℝ)-n)*θ))‖ ≤ K*(d:ℝ)^3 := by
  have pos (i j : ℕ) (hij : j < i) (hd : i < j+d) :
      ‖∑ v ∈ Ico l r, osc (v*(((i:ℝ)-j)*θ))‖ ≤ K*(d:ℝ)^3 := by
    rw [← Nat.cast_sub hij.le]
    apply (h (i-j) (by omega) l r).trans
    gcongr; exact_mod_cast (show i-j ≤ d by omega)
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have eq (v : ℕ) : osc (v*(((m:ℝ)-n)*θ)) = star (osc (v*(((n:ℝ)-m)*θ))) := by
      rw [← osc_neg]; congr 1; ring
    simp_rw [eq]
    rw [← star_sum,norm_star]; exact pos n m hlt hn
  · exact pos m n hgt hm

private theorem log_bound {m N : ℕ} (hm : m ≤ N) : Real.log m ≤ Real.log (N+1) := by
  rcases Nat.eq_zero_or_pos m with rfl | h
  · simp; exact Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  · apply Real.log_le_log (by positivity); exact_mod_cast (show m ≤ N+1 by omega)

/-- Direct von Mangoldt bound for the algebraic phases in the risk proof.
The free parameters U and d control the lengths in Vaughan's identity. -/
theorem vaughan_range_estimate {N U d : ℕ} (hN : 0 < N) (hU : 0 < U) (hd : 0 < d) (hdU : d ≤ U)
    {θ K A D : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (h : ∀ m : ℕ, 0 < m → m ≤ U*U → ∀ l r : ℕ,
      ‖∑ i ∈ Ico l r, osc (i*(m*θ))‖ ≤ K*(m:ℝ)^3)
    (hrows : ∀ M : ℕ, 0 < M → M ≤ N →
      ∑ m ∈ Ico M (2*M), ‖(typeIICoeff U m:ℂ)‖^2 ≤ (M:ℝ)*A^2)
    (hshortDiff : ∀ m n : ℕ, m ≠ n → m < n+d → n < m+d → ∀ u v : ℕ,
      ‖∑ i ∈ Ico u v, osc (i*(((m:ℝ)-n)*θ))‖ ≤ D) :
    let L := Real.log (N+1)
    ‖expPrefix N Λ θ‖ ≤ U*L + 2*L*K*(U:ℝ)^4 + L*K*((U:ℝ)^2)^4 +
      ((Nat.log 2 N:ℝ)+1)*(2*N*A*L*Real.sqrt (1/(d:ℝ)+2*D/U)) := by
  let L := Real.log (N+1)
  have hL : 0 ≤ L := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) N; linarith)
  have hshort : ‖expPrefix N (cutoff U Λ) θ‖ ≤ U*L := by
    have eq : expPrefix N (cutoff U Λ) θ = ∑ n ∈ Ioc 0 (min U N), (Λ n:ℂ)*osc (n*θ) := by
      unfold expPrefix
      have hh : Ioc 0 (min U N) ⊆ Ioc 0 N := Ioc_subset_Ioc le_rfl (min_le_right ..)
      symm; apply sum_subset_zero_on_sdiff hh
      · intro n hn
        obtain ⟨hn,hnot⟩ := mem_sdiff.mp hn; have hh := mem_Ioc.mp hn
        have hno : ¬ n ≤ U := by simp only [mem_Ioc] at hnot; omega
        simp [hno]
      · intro n hn; simp [(mem_Ioc.mp hn).2.trans (min_le_left U N)]
    rw [eq]; apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _ ∈ Ioc 0 (min U N), L := by
        apply sum_le_sum; intro n hn; rw [norm_mul,osc_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg]
        exact vonMangoldt_le_log.trans (log_bound ((mem_Ioc.mp hn).2.trans (min_le_right ..)))
      _ = ((min U N:ℕ):ℝ)*L := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_left U N) hL
  have hlog : ‖expPrefix N (cutoff U (μ : ArithmeticFunction ℝ)*ArithmeticFunction.log) θ‖ ≤
      2*L*K*(U:ℝ)^4 := by
    have hh := typeI_exp_bound N U (cutoff U (μ : ArithmeticFunction ℝ)) ArithmeticFunction.log θ
      (A := 1) (C := 2*L*K) (by norm_num) (by positivity) ?_ ?_ ?_
    · simpa only [one_mul] using hh
    · intro m _; rw [Complex.norm_real,Real.norm_eq_abs,cutoff_apply]
      split_ifs
      · rw [intCoe_apply]; exact_mod_cast (abs_moebius_le_one (n := m))
      · norm_num
    · intro m hm; simp [not_le.mpr hm]
    · intro m hm
      have h' := log_harmonic_bound ((m:ℝ)*θ) (N/m) (by positivity : 0 ≤ K*(m:ℝ)^3) (h m (mem_Ioc.mp hm).1
        (((mem_Ioc.mp hm).2.trans (min_le_left ..)).trans (Nat.le_mul_of_pos_right U hU)))
      apply h'.trans
      have hl : Real.log ((N/m:ℕ)+1) ≤ L := Real.log_le_log (by positivity) (by gcongr; exact Nat.div_le_self ..)
      nlinarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ K*(m:ℝ)^3 by positivity)]
  have hone : ‖expPrefix N (typeICoeff U U*(ζ:ArithmeticFunction ℝ)) θ‖ ≤ L*K*((U:ℝ)^2)^4 := by
    have hh := typeI_exp_bound N (U*U) (typeICoeff U U) (ζ:ArithmeticFunction ℝ) θ hL hK ?_ ?_ ?_
    · simpa only [Nat.cast_mul,sq] using hh
    · intro m hm; rw [Complex.norm_real,Real.norm_eq_abs]; exact (typeI_coeff_bound U U m).trans (log_bound hm)
    · exact fun _ hh ↦ typeI_support hh
    · intro m hm
      have he : ∀ n ∈ Ioc 0 (N/m), (((ζ:ArithmeticFunction ℝ) n):ℂ)*osc (n*(m*θ)) = osc (n*(m*θ)) := by
        intro n hn; simp [natCoe_apply,zeta_apply_ne (mem_Ioc.mp hn).1.ne']
      rw [sum_congr rfl he,← Ico_add_one_add_one_eq_Ioc]
      exact h m (mem_Ioc.mp hm).1 ((mem_Ioc.mp hm).2.trans (min_le_left ..)) _ _
  have htwo := typeII_exp_energy hN hU hd hdU (typeIICoeff U) (remainder U Λ) θ hA hL
    hD hrows ?_ (fun _ hm ↦ typeII_support hm) ?_ hshortDiff
  · rw [vaughan_identity U U,expPrefix_add,expPrefix_sub,expPrefix_add]
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ _ := add_le_add (norm_sub_le ..) htwo
      _ ≤ _ := by
        have hs := norm_add_le (expPrefix N (cutoff U Λ) θ) (expPrefix N (cutoff U (μ : ArithmeticFunction ℝ)*ArithmeticFunction.log) θ)
        linarith only [hs,hshort,hlog,hone]
  · intro n hn; rw [Complex.norm_real,Real.norm_eq_abs,remainder_apply]
    split_ifs
    · rw [abs_of_nonneg vonMangoldt_nonneg]; exact vonMangoldt_le_log.trans (log_bound hn)
    · simpa only [abs_zero] using hL
  · intro n hn; simp [remainder_apply,not_lt.mpr hn]

theorem vaughan_exp_estimate {N U d : ℕ} (hN : 0 < N) (hU : 0 < U) (hd : 0 < d) (hdU : d ≤ U)
    {θ K A : ℝ} (hK : 0 ≤ K) (hA : 0 ≤ A) (h : HarmonicBound θ K)
    (hdiv : ∀ m ≤ 2*N, (m.divisors.card:ℝ) ≤ A) :
    let L := Real.log (N+1)
    ‖expPrefix N Λ θ‖ ≤ U*L + 2*L*K*(U:ℝ)^4 + L*K*((U:ℝ)^2)^4 +
      ((Nat.log 2 N:ℝ)+1)*(2*N*A*L*Real.sqrt (1/(d:ℝ)+2*(K*d^3)/U)) := by
  apply vaughan_range_estimate hN hU hd hdU hK hA (by positivity : 0 ≤ K*(d:ℝ)^3)
    (fun m hm _ ↦ h m hm) _ (fun _ _ hmn hm hn l r ↦ differenced hK h hmn hm hn l r)
  intro M _ hMN
  apply row_energy_of_bound _ (by omega)
  intro m hm
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (typeII_coeff_bound U _).trans (hdiv m ((mem_Ico.mp hm).2.le.trans (Nat.mul_le_mul_left 2 hMN)))

end CommonPrime.PrimeSum
