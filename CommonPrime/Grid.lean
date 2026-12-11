module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace CommonPrime.Grid

def G : ℕ := 10^18
/-- Newton's integer iteration supplies a candidate. The two inequalities check
it before use, so the grid needs no assumption about the convergence speed. -/
def newton (a : ℕ) : ℕ → ℕ → ℕ
  | 0, t => t
  | k+1, t => newton a k ((t+a/t)/2)

def checkedSqrt (a : ℕ) : ℕ :=
  let t := newton a 8 (2^((a.log2+2)/2))
  if t*t ≤ a ∧ a < (t+1)*(t+1) then t else a.sqrt

@[simp] theorem checkedSqrt_eq (a : ℕ) : checkedSqrt a = a.sqrt := by
  unfold checkedSqrt; dsimp only; split
  · exact Nat.eq_sqrt.mpr (by assumption)
  · rfl

def root (n : ℕ) := checkedSqrt (G^2 / n^3)

def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (checkedSqrt n + 1)).all (fun d ↦ decide (d < 2 ∨ ¬d ∣ n))

@[simp] theorem primeTest_iff (n : ℕ) : primeTest n = true ↔ n.Prime := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    checkedSqrt_eq,Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hl,h⟩; exact ⟨hl,fun m hm hu ↦ (h m (by omega)).resolve_left (by omega)⟩
  · rintro ⟨hl,h⟩; exact ⟨hl,fun m hm ↦ or_iff_not_imp_left.mpr (fun hm' ↦ h m (by omega) (by omega))⟩

/-- State components are zeta(3/2), zeta(3), the two unsigned beta sums,
and the lower and upper rounded split-prime products. -/
structure Totals where
  z : ℕ
  z3 : ℕ
  plus : ℕ
  minus : ℕ
  lo : ℕ
  hi : ℕ
  deriving DecidableEq

def step (t : Totals) (n : ℕ) : Totals :=
  let d := (n^3-1)^2
  let u := d+8*n^3
  let take := n%4 = 1 ∧ primeTest n = true
  ⟨t.z + root n, t.z3 + G/n^3,
    t.plus + (if n%2=1 then root (2*n-1) else 0),
    t.minus + (if n%2=0 then root (2*n-1) else 0),
    if take then t.lo*u/d else t.lo,
    if take then (t.hi*u+d-1)/d else t.hi⟩

def totals : ℕ → Totals
  | 0 => ⟨0,0,0,0,G,G⟩
  | k+1 => step (totals k) (k+1)

def advance (start : ℕ) (t : Totals) : ℕ → Totals
  | 0 => t
  | k+1 => step (advance start t k) (start+k+1)

theorem totals_add (m n : ℕ) : totals (m+n) = advance m (totals m) n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (fun t ↦ step t (m+k+1)) ih

end CommonPrime.Grid
