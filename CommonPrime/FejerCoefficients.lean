module

public import CommonPrime.FejerKernel

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset

def fejerFactor (L : ℕ) (k : ℤ) := ((L-k.natAbs:ℕ):ℝ)/L
def frequencies (L : ℕ) := Finset.Icc (-(L:ℤ)) (L:ℤ)
private def pairs (L : ℕ) := range L ×ˢ range L
private def diff (p : ℕ × ℕ) : ℤ := (p.1:ℤ)-p.2

private theorem diff_fiber (L : ℕ) (k : ℤ) :
    ((pairs L).filter (fun p ↦ diff p=k)).card = L-k.natAbs := by
  have mem (i j : ℕ) (v : ℤ) : (i,j) ∈ (pairs L).filter (fun p ↦ diff p=v) ↔
      i < L ∧ j < L ∧ (i:ℤ)-j=v := by
    rw [mem_filter,pairs,mem_product]; simp only [mem_range,diff,and_assoc]
  rw [← card_range (L-k.natAbs)]
  cases k with
  | ofNat k =>
    apply card_bij (fun p _ ↦ p.2)
    · rintro ⟨i,j⟩ h; have H := (mem i j _).mp h
      rw [mem_range]; change j < L-k; simp only [Int.ofNat_eq_natCast] at H; omega
    · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' e
      have H := (mem i j _).mp h
      have H' := (mem i' j' _).mp h'
      dsimp at e; congr 1; omega
    · intro j hj; have H := mem_range.mp hj
      change j < L-k at H
      refine ⟨(k+j,j),(mem _ _ _).mpr ?_,rfl⟩; simp only [Int.ofNat_eq_natCast, Nat.cast_add]; omega
  | negSucc k =>
    apply card_bij (fun p _ ↦ p.1)
    · rintro ⟨i,j⟩ h; have H := (mem i j _).mp h
      rw [mem_range]; change i < L-(k+1); omega
    · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' e
      have H := (mem i j _).mp h
      have H' := (mem i' j' _).mp h'
      dsimp at e; congr 1; omega
    · intro i hi; have H := mem_range.mp hi
      change i < L-(k+1) at H
      refine ⟨(i,i+k+1),(mem _ _ _).mpr ?_,rfl⟩; push_cast; omega

theorem fejer_fourier (L : ℕ) (x : ℝ) :
    (fejerKernel L x:ℂ)=∑ k ∈ frequencies L, (fejerFactor L k:ℂ)*osc (k*x) := by
  let f (z : ℤ) := osc (z*x)
  have fold : ∀ p ∈ pairs L, diff p ∈ frequencies L := by
    rintro ⟨i,j⟩ h; simp [pairs] at h; simp [diff,frequencies]; omega
  have he := sum_fiberwise_of_maps_to fold (fun p ↦ f (diff p))
  rw [fejer_expansion]
  change (∑ i ∈ range L, ∑ j ∈ range L, f (diff (i,j)))/(L:ℂ)=_
  rw [← sum_product (f := fun p : ℕ × ℕ ↦ f (diff p))]
  change (∑ p ∈ pairs L, f (diff p))/(L:ℂ)=_
  rw [← he,sum_div]
  apply sum_congr rfl; intro k _
  have hx : (∑ p ∈ (pairs L).filter (fun p ↦ diff p=k), f (diff p))=
      ∑ _ ∈ (pairs L).filter (fun p ↦ diff p=k), f k := by
    apply sum_congr rfl; intro p hp; rw [(mem_filter.mp hp).2]
  rw [hx,sum_const,diff_fiber]; simp [fejerFactor,f,div_eq_mul_inv]; ring

theorem fejerFactor_bounds (L : ℕ) (k : ℤ) : 0 ≤ fejerFactor L k ∧ fejerFactor L k ≤ 1 := by
  by_cases h : L=0
  · simp [fejerFactor,h]
  · have hl : (0:ℝ)<L := by exact_mod_cast Nat.pos_of_ne_zero h
    exact ⟨by unfold fejerFactor; positivity,(div_le_one hl).mpr (by exact_mod_cast Nat.sub_le L k.natAbs)⟩

theorem fejerFactor_loss {L : ℕ} (hL : 0<L) (k : ℤ) :
    1-fejerFactor L k ≤ (k.natAbs:ℝ)/L := by
  have hl : (0:ℝ)<L := by exact_mod_cast hL
  change _ - _/_ ≤ _; rw [le_div_iff₀ hl,sub_mul,one_mul,div_mul_cancel₀ _ hl.ne']
  have hh : L ≤ (L-k.natAbs)+k.natAbs := by omega
  exact sub_le_iff_le_add'.mpr (by exact_mod_cast hh)

end CommonPrime
