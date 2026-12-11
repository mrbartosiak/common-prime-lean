module

public import CommonPrime.RadialWeights
public import CommonPrime.Boundary

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset

local instance (n : ℕ) : Fintype (Rep n) := Fintype.ofFinite _

private theorem factor_support {L : ℕ} {k : ℤ} (h : fejerFactor L k ≠ 0) : k ∈ frequencies L := by
  have hh : k.natAbs < L := by
    by_contra! hle; exact h (by simp [fejerFactor,Nat.sub_eq_zero_of_le hle])
  change k ∈ Finset.Icc _ _; rw [mem_Icc]
  cases k <;> simp only [Int.ofNat_eq_natCast,Int.natAbs_natCast,Int.natAbs_negSucc] at * <;> omega

private theorem box_in_disk {L Q : ℕ} (hQ : 2*L^2 ≤ Q) {z : ℤ × ℤ}
    (hz : z ∈ frequencies L ×ˢ frequencies L) : z.1^2+z.2^2 ≤ (Q:ℤ) := by
  obtain ⟨hl,hr⟩ := mem_product.mp hz
  have coord {k : ℤ} (hk : k ∈ frequencies L) : k^2 ≤ (L:ℤ)^2 :=
    sq_le_sq.mpr ((abs_le.mpr (mem_Icc.mp hk)).trans_eq (abs_of_nonneg (Int.natCast_nonneg L)).symm)
  calc
    _ ≤ (L:ℤ)^2+(L:ℤ)^2 := add_le_add (coord hl) (coord hr)
    _ = 2*(L:ℤ)^2 := by ring
    _ ≤ (Q:ℤ) := by exact_mod_cast hQ

/-- Regroup a rectangular two-dimensional Fourier sum by its original signed
integer shells. The box is contained in the disk of squared radius Q and the
Fourier multipliers vanish on the additional shell representatives. -/
theorem sum_spectral_shells {L Q : ℕ} (hQ : 2*L^2 ≤ Q) (g : ℤ × ℤ → ℝ) :
    (∑ z ∈ frequencies L ×ˢ frequencies L, planeFactor L z*g z) =
      ∑ n ∈ range (Q+1), ∑ z : Rep n, planeFactor L z.val*g z.val := by
  classical
  let : Finite (Disk Q) := Finite.of_equiv _ (diskShells Q).symm
  let : Fintype (Disk Q) := Fintype.ofFinite _
  let f (z : ℤ × ℤ) := planeFactor L z*g z
  have he : (∑ z : Disk Q, f z.val) = ∑ z ∈ frequencies L ×ˢ frequencies L, f z := by
    apply sum_bij_ne_zero (fun z _ _ ↦ z.val)
    · intro z _ h
      obtain ⟨hc,_⟩ := mul_ne_zero_iff.mp h
      obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hc
      exact mem_product.mpr ⟨factor_support h₁,factor_support h₂⟩
    · intros; apply Subtype.ext; assumption
    · intro z hz h
      exact ⟨⟨z,box_in_disk hQ hz⟩,mem_univ _,h,rfl⟩
    · intros; rfl
  change (∑ z ∈ frequencies L ×ˢ frequencies L, f z)=_
  rw [← he]
  let F (z : (n : Fin (Q+1)) × Rep n.val) := f z.2.val
  change (∑ z : Disk Q, F (diskShells Q z))=_
  rw [(diskShells Q).sum_comp F,Fintype.sum_sigma]
  exact Fin.sum_univ_eq_sum_range (fun n ↦ ∑ z : Rep n, f z.val) (Q+1)

theorem sum_spectral_shells_pos {L Q : ℕ} (hL : 0<L) (hQ : 2*L^2 ≤ Q) (g : ℤ × ℤ → ℝ) :
    (∑ z ∈ frequencies L ×ˢ frequencies L, planeFactor L z*g z) =
      g (0,0)+∑ n ∈ Ioc 0 Q, ∑ z : Rep n, planeFactor L z.val*g z.val := by
  rw [sum_spectral_shells hQ]
  let z₀ : Rep 0 := ⟨(0,0),by norm_num⟩
  have unique (z : Rep 0) : z=z₀ := by
    have hh := z.property
    change z.val.1^2+z.val.2^2=0 at hh
    apply Subtype.ext; apply Prod.ext
    · apply (sq_eq_zero_iff).mp; linarith [sq_nonneg z.val.1,sq_nonneg z.val.2]
    · apply (sq_eq_zero_iff).mp; linarith [sq_nonneg z.val.1,sq_nonneg z.val.2]
  have atZero : (∑ z : Rep 0, planeFactor L z.val*g z.val)=g (0,0) := by
    rw [sum_eq_single z₀]
    · simp [z₀,planeFactor,fejerFactor,hL.ne']
    · intro z _ h; exact (h (unique z)).elim
    · simp
  have partition : range (Q+1)=insert 0 (Ioc 0 Q) := by ext n; simp
  rw [partition,sum_insert (by simp),atZero]

end CommonPrime
