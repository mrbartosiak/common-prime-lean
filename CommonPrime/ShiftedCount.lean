module

public import CommonPrime.DiskAnnulus

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset

abbrev ShiftedDisk (X : ℕ) (u v : ℝ) :=
  {z : ℤ × ℤ // ((z.1:ℝ)+u)^2+((z.2:ℝ)+v)^2 ≤ X}

def shiftedCount (X : ℕ) (u v : ℝ) := Nat.card (ShiftedDisk X u v)

private theorem norm_index (z : ℤ × ℤ) :
    (((z.1^2+z.2^2).toNat:ℕ):ℤ) = z.1^2+z.2^2 := Int.toNat_of_nonneg (by positivity)

/-- Stability of the actual translated lattice count. Inclusion in two
concentric disks reduces the full-boundary error to a finite shell sum. -/
theorem shiftedCount_error {X : ℕ} {u v ρ : ℝ} (hρ : 0 ≤ ρ) (huv : u^2+v^2 ≤ ρ^2)
    (hw : ⌈2*Real.sqrt X*ρ+ρ^2⌉₊ < X) :
    let w := ⌈2*Real.sqrt X*ρ+ρ^2⌉₊
    |(shiftedCount X u v:ℝ)-closedCount X| ≤ ∑ n ∈ Icc (X-w) (X+w), (r₂ n:ℝ) := by
  let w := ⌈2*Real.sqrt X*ρ+ρ^2⌉₊
  let L := X-w-1
  let R := X+w
  have hw' : w < X := hw
  have hl : L < X-w := by dsimp [L]; omega
  have hL : L ≤ X := by dsimp [L]; omega
  have hR : X ≤ R := Nat.le_add_right .. 
  have outer (z : ℤ × ℤ) (hz : ((z.1:ℝ)+u)^2+((z.2:ℝ)+v)^2 ≤ X) :
      z.1^2+z.2^2 ≤ (R:ℤ) := by
    by_cases h : z.1^2+z.2^2 ≤ (X:ℤ)
    · exact h.trans (by exact_mod_cast hR)
    have h' : (X:ℝ) < (z.1:ℝ)^2+(z.2:ℝ)^2 := by exact_mod_cast lt_of_not_ge h
    have hh := (mem_Icc.mp (translated_disk_shell_index _ _ hρ huv (Or.inr ⟨hz,h'⟩))).2
    rw [← norm_index z]; exact_mod_cast hh
  have inner (z : ℤ × ℤ) (hz : z.1^2+z.2^2 ≤ (L:ℤ)) :
      ((z.1:ℝ)+u)^2+((z.2:ℝ)+v)^2 ≤ X := by
    by_contra! h
    have hx : (z.1:ℝ)^2+(z.2:ℝ)^2 ≤ X := by exact_mod_cast hz.trans (by exact_mod_cast hL : (L:ℤ) ≤ X)
    have hh := (mem_Icc.mp (translated_disk_shell_index _ _ hρ huv (Or.inl ⟨hx,h⟩))).1
    have hn : (z.1^2+z.2^2).toNat ≤ L := by rw [← norm_index z] at hz; exact_mod_cast hz
    exact (not_le_of_gt hl) (hh.trans hn)
  let F (z : ShiftedDisk X u v) : Disk R := ⟨z.val,outer _ z.property⟩
  let G (z : Disk L) : ShiftedDisk X u v := ⟨z.val,inner _ z.property⟩
  let : Finite (Disk R) := Finite.of_equiv _ (diskShells R).symm
  have hf : Function.Injective F := fun _ _ he ↦ Subtype.ext (congrArg (fun z : Disk R ↦ z.val) he)
  let : Finite (ShiftedDisk X u v) := Finite.of_injective F hf
  have high : shiftedCount X u v ≤ closedCount R := Nat.card_le_card_of_injective F hf
  have low : closedCount L ≤ shiftedCount X u v := Nat.card_le_card_of_injective G
    (fun _ _ he ↦ Subtype.ext (congrArg (fun z : ShiftedDisk X u v ↦ z.val) he))
  have mono {k j : ℕ} (h : k ≤ j) : closedCount k ≤ closedCount j := by
    simp_rw [closedCount_shells]
    exact sum_le_sum_of_subset (range_mono (by omega))
  have he : closedCount R = closedCount L+∑ n ∈ Icc (X-w) (X+w), r₂ n := by
    simp_rw [closedCount_shells]
    have hs : range (L+1) ⊆ range (R+1) := range_mono (by dsimp [L,R]; omega)
    have hd : range (R+1) \ range (L+1) = Icc (X-w) (X+w) := by
      ext n; simp only [mem_sdiff,mem_range,mem_Icc]; dsimp [R,L]; omega
    rw [← hd,add_comm (∑ n ∈ range (L+1), r₂ n),sum_sdiff hs]
  have he' : (closedCount R:ℝ) = closedCount L+∑ n ∈ Icc (X-w) (X+w), (r₂ n:ℝ) := by exact_mod_cast he
  apply abs_le.mpr
  constructor <;> linarith only [he',(by exact_mod_cast high : (shiftedCount X u v:ℝ) ≤ closedCount R),
    (by exact_mod_cast low : (closedCount L:ℝ) ≤ shiftedCount X u v),
    (by exact_mod_cast mono hL : (closedCount L:ℝ) ≤ closedCount X),
    (by exact_mod_cast mono hR : (closedCount X:ℝ) ≤ closedCount R)]

end CommonPrime
