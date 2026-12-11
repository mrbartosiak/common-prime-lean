module

public import CommonPrime.DivisorEstimate
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section
noncomputable section
namespace CommonPrime
open Finset

private def factorTriple (a b : ℕ) : ℕ × ℕ × ℕ :=
  (a.gcd b, a / a.gcd b, b / a.gcd b)

private def tripleProduct (t : ℕ × ℕ × ℕ) := t.1 * t.2.1 * t.2.2

private theorem factorTriple_product {a b : ℕ} (ha : 0 < a) :
    tripleProduct (factorTriple a b) = a.lcm b := by
  let g := a.gcd b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have h₁ : g*(a/g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have h₂ : g*(b/g) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  apply Nat.eq_of_mul_eq_mul_left hg
  change g*(g*(a/g)*(b/g)) = g*(a.lcm b)
  rw [h₁,show g*(a*(b/g)) = a*(g*(b/g)) by ring,h₂,Nat.gcd_mul_lcm]

/-- Count a pair of divisors of n by their gcd, their two quotients, and
n divided by their lcm. Dropping coprimality gives the three harmonic factors. -/
theorem divisor_square_sum (N : ℕ) :
    (∑ n ∈ Icc 1 N, (n.divisors.card : ℝ)^2) ≤ N*(1+Real.log N)^3 := by
  classical
  let S := Icc 1 N
  let D := S.sigma (fun n ↦ n.divisors ×ˢ n.divisors)
  let T := (S ×ˢ (S ×ˢ S)).sigma (fun t ↦ Icc 1 (N / tripleProduct t))
  let encode : (Σ _ : ℕ, ℕ × ℕ) → (Σ _ : ℕ × ℕ × ℕ, ℕ) :=
    fun ⟨n,a,b⟩ ↦ ⟨factorTriple a b,n / a.lcm b⟩
  let decode : (Σ _ : ℕ × ℕ × ℕ, ℕ) → (Σ _ : ℕ, ℕ × ℕ) :=
    fun ⟨t,d⟩ ↦ ⟨tripleProduct t*d,t.1*t.2.1,t.1*t.2.2⟩
  have recover (x) (hx : x ∈ D) : decode (encode x) = x := by
    obtain ⟨n,a,b⟩ := x
    obtain ⟨_,hab⟩ := mem_sigma.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨had,hn⟩ := Nat.mem_divisors.mp ha
    obtain ⟨hbd,_⟩ := Nat.mem_divisors.mp hb
    dsimp only [decode,encode]
    rw [factorTriple_product (Nat.pos_of_mem_divisors ha),Nat.mul_div_cancel' (Nat.lcm_dvd had hbd)]
    simp only [factorTriple,Nat.mul_div_cancel' (Nat.gcd_dvd_left a b),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)]
  have bound : D.card ≤ T.card := by
    apply card_le_card_of_injOn encode
    · rintro ⟨n,a,b⟩ hx
      obtain ⟨hn,hab⟩ := mem_sigma.mp hx
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      have ha' := Nat.pos_of_mem_divisors ha
      have hb' := Nat.pos_of_mem_divisors hb
      have han := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp ha).2) (Nat.mem_divisors.mp ha).1
      have hbn := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hb).2) (Nat.mem_divisors.mp hb).1
      obtain ⟨hn',hnN⟩ := mem_Icc.mp hn
      have hgn := Nat.gcd_le_left b ha'
      have hl := Nat.lcm_dvd (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp hb).1
      refine mem_sigma.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left b ha',hgn.trans (han.trans hnN)⟩,
        mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.div_gcd_pos_of_pos_left b ha',(Nat.div_le_self ..).trans (han.trans hnN)⟩,
          mem_Icc.mpr ⟨Nat.div_gcd_pos_of_pos_right a hb',(Nat.div_le_self ..).trans (hbn.trans hnN)⟩⟩⟩,?_⟩
      change n / a.lcm b ∈ Icc 1 (N / tripleProduct (factorTriple a b))
      rw [factorTriple_product ha']
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn' hl) (Nat.lcm_pos ha' hb'),Nat.div_le_div_right hnN⟩
    · intro x hx y hy he
      rw [← recover x hx,← recover y hy,he]
  have first : (∑ n ∈ S, (n.divisors.card:ℝ)^2) = D.card := by
    simp [D,card_sigma,card_product,sq]
  have fiber (t : ℕ × ℕ × ℕ) (ht : t ∈ S ×ˢ (S ×ˢ S)) :
      ((Icc 1 (N / tripleProduct t)).card : ℝ) ≤
        (N:ℝ)*((t.1:ℝ)⁻¹*((t.2.1:ℝ)⁻¹*(t.2.2:ℝ)⁻¹)) := by
    obtain ⟨ht₁,ht₂⟩ := mem_product.mp ht
    obtain ⟨ht₂,ht₃⟩ := mem_product.mp ht₂
    have h₁ := (mem_Icc.mp ht₁).1
    have h₂ := (mem_Icc.mp ht₂).1
    have h₃ := (mem_Icc.mp ht₃).1
    have hp : (0:ℝ) < tripleProduct t := by unfold tripleProduct; exact_mod_cast Nat.mul_pos (Nat.mul_pos h₁ h₂) h₃
    have hh : ((N / tripleProduct t : ℕ):ℝ)*(tripleProduct t:ℝ) ≤ N := by
      exact_mod_cast Nat.div_mul_le_self N (tripleProduct t)
    rw [Nat.card_Icc]; simp only [Nat.add_sub_cancel]
    calc
      _ ≤ (N:ℝ)/(tripleProduct t:ℝ) := (le_div_iff₀ hp).mpr hh
      _ = _ := by simp [tripleProduct,div_eq_mul_inv,mul_comm,mul_left_comm]
  calc
    _ = (D.card:ℝ) := first
    _ ≤ (T.card : ℝ) := by exact_mod_cast bound
    _ = ∑ t ∈ S ×ˢ (S ×ˢ S), ((Icc 1 (N / tripleProduct t)).card:ℝ) := by simp [T,card_sigma]
    _ ≤ ∑ t ∈ S ×ˢ (S ×ˢ S), (N:ℝ)*((t.1:ℝ)⁻¹*((t.2.1:ℝ)⁻¹*(t.2.2:ℝ)⁻¹)) := sum_le_sum fiber
    _ = (N:ℝ)*(∑ n ∈ S, (n:ℝ)⁻¹)^3 := by
      simp only [sum_product,← mul_sum,← sum_mul]; ring
    _ ≤ _ := by
      have hh := harmonic_le_one_add_log N
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) hh 3) (Nat.cast_nonneg _)

end CommonPrime
