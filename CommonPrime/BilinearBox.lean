module

public import CommonPrime.Bilinear

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open Finset

/-- An interval partition that also permits empty terminal pieces. -/
theorem sum_interval_partition (e : ℕ → ℕ) (he : Monotone e) (J : ℕ) (f : ℕ → ℂ) :
    ∑ i ∈ Ico (e 0) (e J), f i = ∑ j ∈ range J, ∑ i ∈ Ico (e j) (e (j+1)), f i := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ,← ih,← Ico_union_Ico_eq_Ico (he (Nat.zero_le J)) (he (Nat.le_succ J)),
      sum_union (Ico_disjoint_Ico_consecutive ..)]

theorem row_energy_of_bound {M l r : ℕ} (a : ℕ → ℂ) {A : ℝ} (hw : r-l ≤ M)
    (ha : ∀ v ∈ Ico l r, ‖a v‖ ≤ A) : ∑ v ∈ Ico l r, ‖a v‖^2 ≤ (M:ℝ)*A^2 := by
  calc
    _ ≤ ∑ _ ∈ Ico l r, A^2 := sum_le_sum fun v hv ↦ pow_le_pow_left₀ (norm_nonneg _) (ha v hv) 2
    _ = ((Ico l r).card:ℝ)*A^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast hw) (sq_nonneg _)

/-- A column block of length at most d against a row interval of length at
most M. A common absolute bound for each family of coefficients suffices. -/
theorem bilinear_short_box_energy (M d s t l r : ℕ) (hw : r-l ≤ M) (hd : t-s ≤ d)
    (θ : ℝ) (a b : ℕ → ℂ) (stop : ℕ → ℕ) {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (ha : ∑ v ∈ Ico l r, ‖a v‖^2 ≤ (M:ℝ)*A^2) (hb : ∀ n ∈ Ico s t, ‖b n‖ ≤ B)
    (h : ∀ m ∈ Ico s t, ∀ n ∈ Ico s t, m ≠ n → ∀ u v : ℕ,
      ‖∑ i ∈ Ico u v, osc (i*(((m:ℝ)-n)*θ))‖ ≤ D) :
    ‖∑ v ∈ Ico l r, a v*(∑ n ∈ Ico s t, column θ b stop n v)‖ ≤
      A*B*Real.sqrt ((M:ℝ)*((M:ℝ)*d+D*d^2)) := by
  have hcM : ((Ico l r).card:ℝ) ≤ M := by rw [Nat.card_Ico]; exact_mod_cast hw
  have hcd : ((Ico s t).card:ℝ) ≤ d := by rw [Nat.card_Ico]; exact_mod_cast hd
  have bound {S : Finset ℕ} (f : ℕ → ℝ) {C K : ℝ} (hc : 0 ≤ C) (h : ∀ i ∈ S, f i ≤ C)
      (hS : (S.card:ℝ) ≤ K) : ∑ i ∈ S, f i ≤ K*C := by
    calc
      _ ≤ ∑ _ ∈ S, C := sum_le_sum h
      _ = _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hS hc
  have h₂ := bound (fun n ↦ ‖b n‖^2) (sq_nonneg B) (fun n hn ↦ pow_le_pow_left₀ (norm_nonneg _) (hb n hn) 2) hcd
  have h₃ := bound (fun n ↦ ‖b n‖) hB hb hcd
  have hh := bilinear_block l r (Ico s t) θ a b stop D hD h
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  apply hh.trans
  calc
    _ ≤ ((M:ℝ)*A^2)*((M:ℝ)*(d*B^2)+D*(d*B)^2) := by gcongr
    _ = _ := by simp only [mul_pow,Real.sq_sqrt (show 0 ≤ (M:ℝ)*(M*d+D*d^2) by positivity)]; ring

theorem bilinear_short_box (M d s t l r : ℕ) (hw : r-l ≤ M) (hd : t-s ≤ d)
    (θ : ℝ) (a b : ℕ → ℂ) (stop : ℕ → ℕ) {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hD : 0 ≤ D) (ha : ∀ v ∈ Ico l r, ‖a v‖ ≤ A) (hb : ∀ n ∈ Ico s t, ‖b n‖ ≤ B)
    (h : ∀ m ∈ Ico s t, ∀ n ∈ Ico s t, m ≠ n → ∀ u v : ℕ,
      ‖∑ i ∈ Ico u v, osc (i*(((m:ℝ)-n)*θ))‖ ≤ D) :
    ‖∑ v ∈ Ico l r, a v*(∑ n ∈ Ico s t, column θ b stop n v)‖ ≤
      A*B*Real.sqrt ((M:ℝ)*((M:ℝ)*d+D*d^2)) := by
  exact bilinear_short_box_energy M d s t l r hw hd θ a b stop hA hB hD
    (row_energy_of_bound a hw ha) hb h

/-- Bilinear triangle bound on an entire strip. The hyperbola is represented
by the column endpoints stop, which may depend arbitrarily on n. -/
theorem bilinear_strip_energy (M d N l r : ℕ) (hM : 0 < M) (hd : 0 < d) (hw : r-l ≤ M)
    (hsize : M*d ≤ N) (θ : ℝ) (a b : ℕ → ℂ) (stop : ℕ → ℕ) {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : ∑ v ∈ Ico l r, ‖a v‖^2 ≤ (M:ℝ)*A^2) (hb : ∀ n ≤ N/M, ‖b n‖ ≤ B)
    (h : ∀ m n : ℕ, m ≠ n → m < n+d → n < m+d → ∀ u v : ℕ,
      ‖∑ i ∈ Ico u v, osc (i*(((m:ℝ)-n)*θ))‖ ≤ D) :
    ‖∑ v ∈ Ico l r, a v*(∑ n ∈ range (N/M+1), column θ b stop n v)‖ ≤
      2*(N:ℝ)*A*B*Real.sqrt (1/(d:ℝ)+D/M) := by
  let J := (N/M)/d+1
  let e (j : ℕ) := min (j*d) (N/M+1)
  have he : Monotone e := fun _ _ h ↦ min_le_min_right _ (Nat.mul_le_mul_right d h)
  have last : e J=N/M+1 := min_eq_right ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _))
  have fe (v : ℕ) : ∑ n ∈ range (N/M+1), column θ b stop n v =
      ∑ j ∈ range J, ∑ n ∈ Ico (e j) (e (j+1)), column θ b stop n v := by
    have hh := sum_interval_partition e he J (fun n ↦ column θ b stop n v)
    rw [last,show e 0 = 0 by simp [e],← range_eq_Ico] at hh
    exact hh
  have ht (j : ℕ) : e (j+1)-e j ≤ d := by dsimp [e]; rw [Nat.add_mul,one_mul]; omega
  have hJ : (J:ℝ)*(d:ℝ)*M ≤ 2*N := by
    have hh := Nat.mul_le_mul_right M (Nat.div_mul_le_self (N/M) d)
    have hq := Nat.div_mul_le_self N M
    have hs : d*M ≤ N := by simpa [Nat.mul_comm] using hsize
    have hnat : J*d*M ≤ 2*N := by dsimp [J]; rw [Nat.add_mul,one_mul,Nat.add_mul]; omega
    exact_mod_cast hnat
  have hm' : (0:ℝ) < M := by exact_mod_cast hM
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hsqrt : Real.sqrt ((M:ℝ)*(M*d+D*d^2)) = (d:ℝ)*M*Real.sqrt (1/(d:ℝ)+D/M) := by
    rw [← Real.sqrt_sq (show 0 ≤ (d:ℝ)*M by positivity),← Real.sqrt_mul (sq_nonneg _)]
    congr 1; field_simp
  simp_rw [fe,mul_sum]
  rw [sum_comm]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ range J, A*B*Real.sqrt ((M:ℝ)*(M*d+D*d^2)) := by
      apply sum_le_sum; intro j _
      simp_rw [← mul_sum]
      apply bilinear_short_box_energy M d _ _ l r hw (ht j) θ a b stop hA hB hD ha
      · intro n hn; apply hb; have hx := (mem_Ico.mp hn).2; have := min_le_right ((j+1)*d) (N/M+1); change n < min _ _ at hx; omega
      · intro m hm n hn hmn
        obtain ⟨hl,hu⟩ := mem_Ico.mp hm; obtain ⟨hl',hu'⟩ := mem_Ico.mp hn
        exact h m n hmn (by have := ht j; omega) (by have := ht j; omega)
    _ = ((J:ℝ)*d*M)*(A*B*Real.sqrt (1/(d:ℝ)+D/M)) := by simp [hsqrt]; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hJ (show 0 ≤ A*B*Real.sqrt (1/(d:ℝ)+D/M) by positivity)]

theorem bilinear_strip (M d N l r : ℕ) (hM : 0 < M) (hd : 0 < d) (hw : r-l ≤ M)
    (hsize : M*d ≤ N) (θ : ℝ) (a b : ℕ → ℂ) (stop : ℕ → ℕ) {A B D : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : ∀ v ∈ Ico l r, ‖a v‖ ≤ A) (hb : ∀ n ≤ N/M, ‖b n‖ ≤ B)
    (h : ∀ m n : ℕ, m ≠ n → m < n+d → n < m+d → ∀ u v : ℕ,
      ‖∑ i ∈ Ico u v, osc (i*(((m:ℝ)-n)*θ))‖ ≤ D) :
    ‖∑ v ∈ Ico l r, a v*(∑ n ∈ range (N/M+1), column θ b stop n v)‖ ≤
      2*(N:ℝ)*A*B*Real.sqrt (1/(d:ℝ)+D/M) := by
  exact bilinear_strip_energy M d N l r hM hd hw hsize θ a b stop hA hB hD
    (row_energy_of_bound a hw ha) hb h

end CommonPrime.PrimeSum
