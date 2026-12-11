module

public import CommonPrime.PhaseAverages

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset Filter Census PrimeSum
open scoped Topology

def sampledCos (θ d : ℝ) (p : ℕ) := Real.cos (2*Real.pi*p*θ+d)

theorem cosine_average (s : Finset ℕ) (θ d : ℝ) :
    (∑ p ∈ s, sampledCos θ d p)/s.card =
      (Complex.exp ((d:ℂ)*Complex.I)*((∑ p ∈ s, osc (p*θ))/s.card)).re := by
  rw [← mul_div_assoc,Complex.div_natCast_re,mul_sum,Complex.re_sum]
  congr 1; apply sum_congr rfl; intro p _
  rw [osc,← Complex.exp_add, sampledCos,← Complex.exp_ofReal_mul_I_re]
  congr 2; push_cast; ring

theorem cosine_average_abs (s : Finset ℕ) (θ d : ℝ) :
    |(∑ p ∈ s, sampledCos θ d p)/s.card| ≤ ‖(∑ p ∈ s, osc (p*θ))/(s.card:ℂ)‖ := by
  rw [cosine_average]
  apply (Complex.abs_re_le_norm _).trans_eq
  rw [norm_mul]; simp [Complex.norm_exp]

theorem sampledCos_mul (m n : ℕ) (d : ℝ) (p : ℕ) :
    sampledCos (Real.sqrt m) d p*sampledCos (Real.sqrt n) d p =
      (1/2:ℝ)*(sampledCos (Real.sqrt m-Real.sqrt n) 0 p+sampledCos (Real.sqrt m+Real.sqrt n) (d+d) p) := by
  have h := Real.two_mul_cos_mul_cos (2*Real.pi*p*Real.sqrt m+d) (2*Real.pi*p*Real.sqrt n+d)
  unfold sampledCos
  rw [show 2*Real.pi*p*(Real.sqrt m-Real.sqrt n)+0 =
    (2*Real.pi*p*Real.sqrt m+d)-(2*Real.pi*p*Real.sqrt n+d) by ring,
    show 2*Real.pi*p*(Real.sqrt m+Real.sqrt n)+(d+d) =
    (2*Real.pi*p*Real.sqrt m+d)+(2*Real.pi*p*Real.sqrt n+d) by ring]
  linarith

theorem primeAverage_add (T : ℕ) (f g : ℕ → ℝ) :
    primeAverage T (fun p ↦ f p+g p) = primeAverage T f+primeAverage T g := by simp [primeAverage,sum_add_distrib,add_div]

theorem primeAverage_mul (T : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    primeAverage T (fun p ↦ c*f p) = c*primeAverage T f := by simp [primeAverage,← mul_sum,mul_div_assoc]

theorem primeAverage_one : Tendsto (fun T ↦ primeAverage T (fun _ ↦ 1)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [primes3_card_atTop.eventually_ge_atTop 1] with T ht
  simp [primeAverage,Nat.ne_of_gt ht]

theorem sampledCos_limit {m n : ℕ} (hm : ¬IsSquare m) (α d : ℝ)
    (h : α=Real.sqrt m+Real.sqrt n ∨ (m ≠ n ∧ α=Real.sqrt m-Real.sqrt n)) :
    Tendsto (fun T ↦ primeAverage T (sampledCos α d)) atTop (𝓝 0) := by
  have hh := prefix_phase_mean_zero 1 (by decide) m n (by simpa using hm) α (by simpa [lambda] using h)
  have hc := (Complex.continuous_re.tendsto 0).comp (by simpa using hh.const_mul (Complex.exp ((d:ℂ)*Complex.I)))
  simpa only [Function.comp_def,primeAverage,cosine_average,residuePrefix,Complex.zero_re] using hc

theorem sampledCos_pair_limit {m n : ℕ} (hm : ¬IsSquare m) (d : ℝ) :
    Tendsto (fun T ↦ primeAverage T (fun p ↦ sampledCos (Real.sqrt m) d p*sampledCos (Real.sqrt n) d p)) atTop
      (𝓝 (if m=n then 1/2 else 0)) := by
  have hsum := sampledCos_limit (n := n) hm _ (d+d) (Or.inl rfl)
  have hdiff : Tendsto (fun T ↦ primeAverage T (sampledCos (Real.sqrt m-Real.sqrt n) 0)) atTop (𝓝 (if m=n then 1 else 0)) := by
    by_cases h : m=n
    · subst n
      simp only [sub_self,ite_true]
      have he : sampledCos 0 0 = fun _ ↦ 1 := by funext p; simp [sampledCos]
      rw [he]; exact primeAverage_one
    · simpa [h] using sampledCos_limit hm _ 0 (Or.inr ⟨h,rfl⟩)
  simp_rw [sampledCos_mul,primeAverage_mul,primeAverage_add]
  convert (hdiff.add hsum).const_mul (1/2:ℝ) using 2; split_ifs <;> norm_num

end CommonPrime
