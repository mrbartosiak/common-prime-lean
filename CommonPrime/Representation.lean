module

public import Mathlib.Data.Int.Interval
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CommonPrime

theorem norm_doubling (u v : ℤ) :
    (u - v)^2 + (u + v)^2 = 2 * (u^2 + v^2) := by
  ring

/-- All signed, ordered lattice representations, including those on the axes. -/
def Rep (n : ℕ) := {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = (n : ℤ)}

private theorem coord_bounds (x y : ℤ) (n : ℕ) (h : x^2 + y^2 = (n : ℤ)) :
    x ∈ Set.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1) := by
  constructor <;> nlinarith [sq_nonneg y, Int.le_self_sq x, Int.le_self_sq (-x)]

instance (n : ℕ) : Finite (Rep n) := by
  let I := Set.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)
  let f (z : Rep n) : I × I :=
    (⟨z.val.1, coord_bounds _ _ n z.property⟩,
     ⟨z.val.2, coord_bounds _ _ n (by rw [add_comm]; exact z.property)⟩)
  exact Finite.of_injective f fun z w h ↦ Subtype.ext
    (Prod.ext (congrArg (fun p : I × I ↦ p.1.val) h)
      (congrArg (fun p : I × I ↦ p.2.val) h))

noncomputable def r₂ (n : ℕ) := Nat.card (Rep n)

private theorem half_exact (s t : ℤ) (n : ℕ)
    (h : s^2 + t^2 = ((2*n : ℕ) : ℤ)) :
    2 * ((s+t)/2) = s+t ∧ 2 * ((t-s)/2) = t-s := by
  have he : Even (s^2 + t^2) := by rw [h]; exact ⟨n, by push_cast; ring⟩
  constructor <;> apply Int.mul_ediv_cancel' <;>
    simpa [sq, parity_simps, ← even_iff_two_dvd, iff_comm] using he

def repDoubleEquiv (n : ℕ) : Rep n ≃ Rep (2*n) where
  toFun := fun ⟨⟨u,v⟩, h⟩ ↦ ⟨(u-v,u+v), by
    change (u-v)^2 + (u+v)^2 = _
    rw [norm_doubling]; simpa using h⟩
  invFun := fun ⟨⟨s,t⟩, h⟩ ↦ ⟨((s+t)/2,(t-s)/2), by
    change s^2+t^2 = _ at h
    obtain ⟨hp,hm⟩ := half_exact _ _ _ h
    change ((s+t)/2)^2 + ((t-s)/2)^2 = _
    push_cast at h
    nlinarith only [congrArg (· ^ 2) hp, congrArg (· ^ 2) hm, h]⟩
  left_inv := by
    rintro ⟨⟨u,v⟩, h⟩
    apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨⟨s,t⟩, h⟩
    obtain ⟨hp,hm⟩ := half_exact s t n h
    apply Subtype.ext; apply Prod.ext <;> dsimp <;> omega

theorem r₂_double (n : ℕ) : r₂ (2*n) = r₂ n :=
  Nat.card_congr (repDoubleEquiv n).symm

end CommonPrime
