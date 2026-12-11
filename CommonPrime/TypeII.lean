module

public import CommonPrime.BilinearBox
public import CommonPrime.ConvolutionSum

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open ArithmeticFunction Finset

/-- Vaughan's Type II term on a truncated hyperbola, with the exponential
sum estimate needed only at index differences of size less than d. -/
theorem typeII_exp_energy {N U V d : ℕ} (hN : 0 < N) (hU : 0 < U) (hd : 0 < d) (hdV : d ≤ V)
    (f g : ArithmeticFunction ℝ) (θ : ℝ) {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ∀ M : ℕ, 0 < M → M ≤ N → ∑ m ∈ Ico M (2*M), ‖(f m:ℂ)‖^2 ≤ (M:ℝ)*A^2) (hg : ∀ n ≤ N, ‖(g n:ℂ)‖ ≤ B)
    (hf₀ : ∀ m ≤ U, f m=0) (hg₀ : ∀ n ≤ V, g n=0)
    (h : ∀ m n : ℕ, m ≠ n → m < n+d → n < m+d → ∀ u v : ℕ,
      ‖∑ i ∈ Ico u v, osc (i*(((m:ℝ)-n)*θ))‖ ≤ D) :
    ‖expPrefix N (f*g) θ‖ ≤ ((Nat.log 2 N:ℝ)+1)*(2*N*A*B*Real.sqrt (1/(d:ℝ)+2*D/U)) := by
  let row (m : ℕ) := (f m:ℂ)*∑ n ∈ Ioc 0 (N/m), (g n:ℂ)*osc (n*(m*θ))
  let J := Nat.log 2 N+1
  let stop (n : ℕ) := N/n+1
  have he (m M : ℕ) (hM : 0 < M) (hm : M ≤ m) :
      row m = (f m:ℂ)*∑ n ∈ range (N/M+1), column θ (fun k ↦ (g k:ℂ)) stop n m := by
    dsimp only [row]; congr 1
    have hh : Ioc 0 (N/m) ⊆ range (N/M+1) := by
      intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le ((mem_Ioc.mp hn).2.trans (Nat.div_le_div_left hm hM)))
    rw [← sum_subset hh (f := fun n ↦ column θ (fun k ↦ (g k:ℂ)) stop n m) (by
      intro n hn hnot
      by_cases h0 : n=0
      · subst n; simp [column]
      · have hx : N/m < n := by simp only [mem_Ioc, Nat.pos_of_ne_zero h0,true_and,not_le] at hnot; exact hnot
        have hprod := (Nat.div_lt_iff_lt_mul (hM.trans_le hm)).mp hx
        have hcut : ¬m < stop n := by
          change ¬ m < N/n+1
          have := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero h0)).mpr (by rwa [Nat.mul_comm] : N < m*n)
          omega
        simp [column,hcut])]
    apply sum_congr rfl; intro n hn
    obtain ⟨hn₀,hn⟩ := mem_Ioc.mp hn
    have hprod := (Nat.le_div_iff_mul_le (hM.trans_le hm)).mp hn
    have hm' : m < stop n := Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hn₀).mpr (by rwa [Nat.mul_comm]))
    simp only [column,hm',↓reduceIte]; congr 2; ring
  have pad : expPrefix N (f*g) θ = ∑ m ∈ Ico 1 (2^J), row m := by
    rw [convolution_prefix]; apply sum_subset_zero_on_sdiff (fun m hm ↦ ?_) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨h0,hN'⟩ := mem_Ioc.mp hm
      exact mem_Ico.mpr ⟨h0,hN'.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)⟩
    · obtain ⟨hm,hnot⟩ := mem_sdiff.mp hm
      obtain ⟨h0,_⟩ := mem_Ico.mp hm
      have hh : N < m := by have hh : ¬ (0 < m ∧ m ≤ N) := fun h ↦ hnot (mem_Ioc.mpr h); omega
      simp [Nat.div_eq_of_lt hh]
  have partition := sum_interval_partition (fun j ↦ 2^j) (fun _ _ hh ↦ Nat.pow_le_pow_right (by decide) hh) J row
  simp only [pow_zero] at partition
  rw [pad,partition]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ range J, 2*N*A*B*Real.sqrt (1/(d:ℝ)+2*D/U) := by
      apply sum_le_sum; intro j hj
      let M := 2^j
      have hM : 0 < M := by dsimp [M]; positivity
      have hMN : M ≤ N := (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ (mem_range.mp hj))).trans (Nat.pow_log_le_self _ hN.ne')
      rw [pow_succ']
      change ‖∑ m ∈ Ico M (2*M), row m‖ ≤ _
      by_cases hsmall : 2*M ≤ U
      · rw [sum_eq_zero (fun m hm ↦ by dsimp [row]; rw [hf₀ m ((mem_Ico.mp hm).2.le.trans hsmall)]; simp),norm_zero]
        positivity
      by_cases hlarge : M*d ≤ N
      · have he' := sum_congr rfl (fun m (hm : m ∈ Ico M (2*M)) ↦ he m M hM (mem_Ico.mp hm).1)
        rw [he']
        apply (bilinear_strip_energy M d N M (2*M) hM hd (by omega) hlarge θ _ _ stop hA hB hD
          (hf M hM hMN)
          (fun n hn ↦ hg n (hn.trans (Nat.div_le_self ..))) h).trans
        apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (add_le_add le_rfl ?_)) (by positivity)
        apply (div_le_div_iff₀ (by exact_mod_cast hM : (0:ℝ)<M) (by exact_mod_cast hU : (0:ℝ)<U)).mpr
        have hUM : (U:ℝ) ≤ 2*M := by exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hsmall))
        nlinarith only [mul_le_mul_of_nonneg_left hUM hD]
      · have he' : ∀ m ∈ Ico M (2*M), row m=0 := by
          intro m hm
          have hh : N/M < d := (Nat.div_lt_iff_lt_mul hM).mpr (by rw [Nat.mul_comm]; omega)
          dsimp [row]; rw [sum_eq_zero]; simp
          intro n hn; have hnm := (mem_Ioc.mp hn).2.trans (Nat.div_le_div_left (mem_Ico.mp hm).1 hM)
          rw [hg₀ n ((hnm.trans hh.le).trans hdV)]; simp
        rw [sum_eq_zero he',norm_zero]; positivity
    _ = _ := by simp [J]

theorem typeII_exp_bound {N U V d : ℕ} (hN : 0 < N) (hU : 0 < U) (hd : 0 < d) (hdV : d ≤ V)
    (f g : ArithmeticFunction ℝ) (θ : ℝ) {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hf : ∀ m ≤ 2*N, ‖(f m:ℂ)‖ ≤ A) (hg : ∀ n ≤ N, ‖(g n:ℂ)‖ ≤ B)
    (hf₀ : ∀ m ≤ U, f m=0) (hg₀ : ∀ n ≤ V, g n=0)
    (h : ∀ m n : ℕ, m ≠ n → m < n+d → n < m+d → ∀ u v : ℕ,
      ‖∑ i ∈ Ico u v, osc (i*(((m:ℝ)-n)*θ))‖ ≤ D) :
    ‖expPrefix N (f*g) θ‖ ≤ ((Nat.log 2 N:ℝ)+1)*(2*N*A*B*Real.sqrt (1/(d:ℝ)+2*D/U)) := by
  apply typeII_exp_energy hN hU hd hdV f g θ hA hB hD _ hg hf₀ hg₀ h
  intro M _ hMN
  apply row_energy_of_bound _ (by omega)
  exact fun m hm ↦ hf m ((mem_Ico.mp hm).2.le.trans (Nat.mul_le_mul_left 2 hMN))

end CommonPrime.PrimeSum
