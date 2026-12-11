module

public import CommonPrime.UpperBlock

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset Census

/-- A moving frequency block with a fixed multiplier at each squared norm.
The multiplier may depend on the sampling interval, uniformly in its values. -/
def taperBlock (c : ℕ → ℝ) (a : ℕ) (K : ℝ) (p : ℕ) :=
  ∑ n ∈ blockIndices a K, if n ≤ movingCutoff p^2 then
    c n*weight n*Real.cos (2*Real.pi*p*lambda a n-3*Real.pi/4) else 0

theorem taperBlock_gram (c : ℕ → ℝ) (hc : ∀ n, |c n| ≤ 1) (a Z : ℕ) (K : ℝ) :
    (∑ p ∈ Ioc Z (2*Z), (Real.pi*taperBlock c a K p)^2) ≤ blockMajorant a Z K := by
  classical
  let V := Ioc Z (2*Z)
  let s := blockIndices a K
  let A (n v : ℕ) := (c n:ℂ)*clippedAtom a n v
  let z := Complex.exp (((-(3*Real.pi/4):ℝ):ℂ)*Complex.I)
  have hz : ‖z‖=1 := by simp [z,Complex.norm_exp]
  have ro (x : ℝ) : (z*osc x).re=Real.cos (2*Real.pi*x-3*Real.pi/4) := by
    unfold osc z; rw [← Complex.exp_add,← Complex.exp_ofReal_mul_I_re]
    congr 2; push_cast; ring
  have re (v : ℕ) : Real.pi*taperBlock c a K v=(z*∑ n ∈ s, A n v).re := by
    unfold taperBlock; rw [mul_sum,mul_sum,Complex.re_sum]
    apply sum_congr rfl; intro n _
    by_cases hn : n ≤ movingCutoff v^2
    · simp only [A,clippedAtom,hn,↓reduceIte]
      rw [mul_left_comm z,Complex.re_ofReal_mul,mul_left_comm z,Complex.re_ofReal_mul,ro]
      unfold weight rawWeight; field_simp
    · simp [hn,A,clippedAtom]
  have major (v : ℕ) : (Real.pi*taperBlock c a K v)^2 ≤ ‖∑ n ∈ s, A n v‖^2 := by
    rw [re]; have he := Complex.sq_norm_sub_sq_re (z*∑ n ∈ s, A n v)
    rw [norm_mul,hz,one_mul] at he; linarith [sq_nonneg (z*∑ n ∈ s, A n v).im]
  have gram : (∑ v ∈ V, ((‖∑ n ∈ s, A n v‖^2:ℝ):ℂ)) =
      ∑ p ∈ s ×ˢ s, ∑ v ∈ V, A p.1 v*star (A p.2 v) := by
    rw [sum_comm]; apply sum_congr rfl; intro v _
    rw [Complex.ofReal_pow,← Complex.mul_conj']
    change (∑ m ∈ s, A m v)*((starRingEnd ℂ) (∑ n ∈ s, A n v))=_
    rw [map_sum,sum_mul,sum_product]; apply sum_congr rfl; intro m _; rw [mul_sum]; rfl
  have entry (m n : ℕ) : (∑ v ∈ V, A m v*star (A n v)) =
      ((c m*c n:ℝ):ℂ)*(∑ v ∈ V, clippedAtom a m v*star (clippedAtom a n v)) := by
    rw [mul_sum]; apply sum_congr rfl; intro v _
    simp [A,Complex.ofReal_mul]; ring
  calc
    _ ≤ ∑ v ∈ V, ‖∑ n ∈ s, A n v‖^2 := sum_le_sum (fun v _ ↦ major v)
    _ = ‖∑ v ∈ V, ((‖∑ n ∈ s, A n v‖^2:ℝ):ℂ)‖ := by
      rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ ↦ sq_nonneg _))]
    _ ≤ ∑ p ∈ s ×ˢ s, ‖∑ v ∈ V, A p.1 v*star (A p.2 v)‖ := gram ▸ norm_sum_le _ _
    _ ≤ _ := by
      apply sum_le_sum; rintro ⟨m,n⟩ _
      rw [entry,show V=Ioc Z (2*Z) from rfl,gram_entry,norm_mul,norm_mul,Complex.norm_real,
        Real.norm_eq_abs,abs_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold rawWeight; positivity : 0 ≤ rawWeight m*rawWeight n)]
      change |c m| * |c n| * _ ≤ _
      apply mul_le_of_le_one_left (mul_nonneg (by unfold rawWeight; positivity) (norm_nonneg _))
      exact (mul_le_mul (hc m) (hc n) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

end CommonPrime
