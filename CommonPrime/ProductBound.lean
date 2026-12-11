module

public import CommonPrime.Enclosure
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

@[expose] public section
noncomputable section
namespace CommonPrime
open MeasureTheory Filter Set Finset
open scoped Real Topology

def splitExcess (p : ℕ) : ℝ :=
  if p%4 = 1 ∧ p.Prime then 8*(p:ℝ)^3/((p:ℝ)^3-1)^2 else 0

theorem split_bounds (p : ℕ) :
    0 ≤ splitExcess p ∧ splitExcess p ≤ 10*(p:ℝ)^(-(3:ℝ)) := by
  unfold splitExcess
  split_ifs with h
  · have hp := h.2.two_le
    have := prime_factor_excess (p := p) (by omega)
    rw [Real.rpow_neg (by positivity)]
    simpa [div_eq_mul_inv] using this
  · exact ⟨le_rfl,by positivity⟩

theorem omitted_product_log {M : ℕ} (hM : 0 < M) :
    let f := fun i : ℕ ↦ 1+splitExcess (i+M+1)
    0 ≤ (∑' i, Real.log (f i)) ∧ (∑' i, Real.log (f i)) ≤ 5/(M:ℝ)^2 ∧
      Real.exp (∑' i, Real.log (f i)) = ∏' i, f i := by
  have hs : Summable (fun i : ℕ ↦ 10*((i+M+1:ℕ):ℝ)^(-(3:ℝ))) :=
    ((Real.summable_nat_rpow.mpr (by norm_num : -(3:ℝ) < -1)).comp_injective
      (show Function.Injective (fun i : ℕ ↦ i+M+1) from fun i j h ↦ by dsimp at h; omega)).mul_left 10
  have hl (i : ℕ) : 0 ≤ Real.log (1+splitExcess (i+M+1)) :=
    Real.log_nonneg (by linarith [(split_bounds (i+M+1)).1])
  have hu (i : ℕ) : Real.log (1+splitExcess (i+M+1)) ≤ 10*((i+M+1:ℕ):ℝ)^(-(3:ℝ)) := by
    have hp := (split_bounds (i+M+1)).1
    have h := Real.log_le_sub_one_of_pos (show 0 < 1+splitExcess (i+M+1) by linarith)
    linarith [(split_bounds (i+M+1)).2]
  have hsum := Summable.of_nonneg_of_le hl hu hs
  refine ⟨tsum_nonneg hl, (hsum.tsum_le_tsum hu hs).trans ?_,
    Real.rexp_tsum_eq_tprod (fun i ↦ by linarith [(split_bounds (i+M+1)).1]) hsum⟩
  rw [tsum_mul_left]
  have ht := (zeta_tail_box (d := -(3:ℝ)) (by norm_num) hM).2
  apply (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 10)).trans
  norm_num [Real.rpow_neg (Nat.cast_nonneg M),div_eq_mul_inv]; ring_nf; rfl

theorem omitted_product_box {M : ℕ} (hM : 3 ≤ M) :
    let P := ∏' i : ℕ, (1 + splitExcess (i+M+1))
    1 ≤ P ∧ P ≤ (1-5/(M:ℝ)^2)⁻¹ := by
  obtain ⟨hl,hu,he⟩ := omitted_product_log (M := M) (by omega)
  dsimp only at *
  rw [← he]
  have hm : (3:ℝ) ≤ M := by exact_mod_cast hM
  have hpos : 0 < 1-5/(M:ℝ)^2 := by
    rw [sub_pos,div_lt_one (by positivity)]; nlinarith
  refine ⟨Real.one_le_exp hl, ?_⟩
  rw [← one_div,le_div_iff₀ hpos]
  let L := ∑' i : ℕ, Real.log (1+splitExcess (i+M+1))
  have h : 1-5/(M:ℝ)^2 ≤ Real.exp (-L) := by linarith [Real.add_one_le_exp (-L)]
  exact (mul_le_mul_of_nonneg_left h (Real.exp_pos L).le).trans (by rw [← Real.exp_add]; simp)

/-- Directed rounding of both endpoints at a single integer product update. -/
theorem product_rounding {lo hi u d : ℕ} (hd : 0 < d) {x : ℝ}
    (hlo : (lo:ℝ) ≤ x) (hhi : x ≤ hi) :
    ((lo*u/d : ℕ):ℝ) ≤ x*(u:ℝ)/d ∧ x*(u:ℝ)/d ≤ (((hi*u+d-1)/d : ℕ):ℝ) := by
  constructor
  · have h := (quotient_bounds (lo*u) d hd).1
    push_cast at h
    exact h.trans (by gcongr)
  · have h : hi*u ≤ d*((hi*u+d-1)/d) := by
      have := Nat.mod_add_div (hi*u+d-1) d
      have := Nat.mod_lt (hi*u+d-1) hd
      omega
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      _ ≤ (hi:ℝ)*u := by gcongr
      _ ≤ _ := by rw [mul_comm _ (d:ℝ)]; exact_mod_cast h

end CommonPrime
