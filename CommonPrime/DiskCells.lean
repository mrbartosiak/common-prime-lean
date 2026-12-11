module

public import CommonPrime.DiskSlice
public import CommonPrime.ShiftedCount

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Set Finset

def centerCell : Set (ℝ × ℝ) :=
  Set.Ioc (-(1/2:ℝ)) (1/2) ×ˢ Set.Ioc (-(1/2:ℝ)) (1/2)
def latticePoint (z : ℤ × ℤ) : ℝ × ℝ := ((z.1:ℝ),(z.2:ℝ))
def diskCellIndices (X : ℕ) := (Finset.Icc (-(X:ℤ)-2) ((X:ℤ)+2)) ×ˢ (Finset.Icc (-(X:ℤ)-2) ((X:ℤ)+2))
def diskCell (z : ℤ × ℤ) := (fun x ↦ latticePoint z+x) '' centerCell

theorem measurable_centerCell : MeasurableSet centerCell := measurableSet_Ioc.prod measurableSet_Ioc

private theorem abs_coord {X : ℕ} {u : ℝ × ℝ} (hu : u ∈ planeDisk (Real.sqrt X)) :
    |u.1| ≤ Real.sqrt X ∧ |u.2| ≤ Real.sqrt X := by
  change u.1^2+u.2^2 ≤ (Real.sqrt X)^2 at hu
  constructor <;> apply (sq_le_sq.mp _).trans_eq (abs_of_nonneg (Real.sqrt_nonneg _)) <;>
    linarith [sq_nonneg u.1,sq_nonneg u.2]

private theorem index_coord {X : ℕ} {i : ℤ} {u : ℝ} (hu : u ∈ Set.Ioc (-(1/2:ℝ)) (1/2))
    (h : |(i:ℝ)+u| ≤ Real.sqrt X) : i ∈ Finset.Icc (-(X:ℤ)-2) ((X:ℤ)+2) := by
  have hs : Real.sqrt X ≤ (X:ℝ)+1 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg _)]; nlinarith [sq_nonneg (X:ℝ),Nat.cast_nonneg (α := ℝ) X]
  obtain ⟨hl,hh⟩ := abs_le.mp h
  apply Finset.mem_Icc.mpr
  constructor
  · exact_mod_cast (show -(X:ℝ)-2 ≤ i by linarith [hu.2])
  · exact_mod_cast (show (i:ℝ) ≤ X+2 by linarith [hu.1])

theorem diskCell_index {X : ℕ} (z : ℤ × ℤ) {u : ℝ × ℝ} (hu : u ∈ centerCell)
    (h : latticePoint z+u ∈ planeDisk (Real.sqrt X)) : z ∈ diskCellIndices X := by
  obtain ⟨h₁,h₂⟩ := abs_coord h
  exact Finset.mem_product.mpr ⟨index_coord hu.1 h₁,index_coord hu.2 h₂⟩

private theorem unique_coord {i j : ℤ} {x y : ℝ}
    (hx : x ∈ Set.Ioc (-(1/2:ℝ)) (1/2)) (hy : y ∈ Set.Ioc (-(1/2:ℝ)) (1/2))
    (he : (i:ℝ)+x=j+y) : i=j := by
  have h₁ : i < j+1 := by exact_mod_cast (show (i:ℝ) < j+1 by linarith [hx.1,hy.2])
  have h₂ : j < i+1 := by exact_mod_cast (show (j:ℝ) < i+1 by linarith [hy.1,hx.2])
  omega

theorem diskCell_disjoint {z w : ℤ × ℤ} (hne : z≠w) : Disjoint (diskCell z) (diskCell w) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,he⟩
  apply hne; apply Prod.ext
  · exact unique_coord hu.1 hv.1 (congrArg Prod.fst he.symm)
  · exact unique_coord hu.2 hv.2 (congrArg Prod.snd he.symm)

theorem diskCells_cover (X : ℕ) :
    planeDisk (Real.sqrt X) ⊆ ⋃ z ∈ diskCellIndices X, diskCell z := by
  intro x hx
  let z : ℤ × ℤ := (⌈x.1-1/2⌉,⌈x.2-1/2⌉)
  let u := x-latticePoint z
  have hcell (v : ℝ) : v-(⌈v-1/2⌉:ℤ) ∈ Set.Ioc (-(1/2:ℝ)) (1/2) := by
    constructor <;> linarith [Int.le_ceil (v-1/2),Int.ceil_lt_add_one (v-1/2)]
  have hu : u ∈ centerCell := ⟨hcell _,hcell _⟩
  have he : latticePoint z+u=x := add_sub_cancel .. 
  exact Set.mem_iUnion₂.mpr ⟨z,diskCell_index z hu (he ▸ hx),u,hu,he⟩

/-- Finite periodization of the full closed-disk count on the centered cell. -/
theorem shiftedCount_cell {X : ℕ} {u : ℝ × ℝ} (hu : u ∈ centerCell) :
    (shiftedCount X u.1 u.2:ℝ) =
      ∑ z ∈ diskCellIndices X, (planeDisk (Real.sqrt X)).indicator (fun _ ↦ (1:ℝ)) (latticePoint z+u) := by
  classical
  let D := planeDisk (Real.sqrt X)
  let s := (diskCellIndices X).filter (fun z ↦ latticePoint z+u ∈ D)
  have cond (z : ℤ × ℤ) : latticePoint z+u ∈ D ↔ ((z.1:ℝ)+u.1)^2+((z.2:ℝ)+u.2)^2 ≤ X := by
    change _ ≤ (Real.sqrt X)^2 ↔ _; rw [Real.sq_sqrt (Nat.cast_nonneg _)]; rfl
  let e : ShiftedDisk X u.1 u.2 ≃ ↥s :=
    { toFun := fun z ↦ ⟨z.val,mem_filter.mpr ⟨diskCell_index _ hu ((cond _).mpr z.property),(cond _).mpr z.property⟩⟩
      invFun := fun z ↦ ⟨z.val,(cond _).mp (mem_filter.mp z.property).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have card : shiftedCount X u.1 u.2=s.card := (Nat.card_congr e).trans (by simp [Nat.card_eq_fintype_card])
  rw [card]
  calc
    (s.card:ℝ) = ∑ _ ∈ s, (1:ℝ) := by simp
    _ = _ := by
      rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro z _
      by_cases hz : latticePoint z+u ∈ D <;> simp [D] at hz ⊢ <;> simp [hz]

end CommonPrime
