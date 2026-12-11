module

public import CommonPrime.Representation
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Probability.ProductMeasure

@[expose] public section
noncomputable section
namespace CommonPrime
open MeasureTheory
open scoped Real

theorem exists_parts (m : ℕ) :
    ∃ k c : ℕ, k^2*c = m ∧ Squarefree c ∧ (c = 1 ↔ IsSquare m) := by
  by_cases hs : IsSquare m
  · obtain ⟨k,hk⟩ := hs
    exact ⟨k,1,by simpa [sq] using hk.symm, squarefree_one, by simp [hk, IsSquare.mul_self]⟩
  · obtain ⟨k,c,h,hc⟩ := exists_sq_mul_squarefree m
    refine ⟨k,c,h,hc, ?_⟩
    constructor
    · rintro rfl; exact ⟨k, by simpa [sq] using h.symm⟩
    · exact fun h ↦ (hs h).elim

def harmonic (m : ℕ) := (exists_parts m).choose
def radical (m : ℕ) := (exists_parts m).choose_spec.choose

theorem parts_spec (m : ℕ) : harmonic m ^ 2 * radical m = m ∧
    Squarefree (radical m) ∧ (radical m = 1 ↔ IsSquare m) :=
  (exists_parts m).choose_spec.choose_spec

abbrev Label := {c : ℕ // 1 < c ∧ Squarefree c}
abbrev Phases := Label → AddCircle (1 : ℝ)
def phaseLaw : Measure Phases := Measure.infinitePi (fun _ : Label ↦ AddCircle.haarAddCircle)
instance : IsProbabilityMeasure phaseLaw := by unfold phaseLaw; infer_instance

def offset (c : Label) : AddCircle (1 : ℝ) :=
  if Odd c.val then ((1/2 : ℝ) : AddCircle (1 : ℝ)) else 0
def shift (u : Phases) : Phases := fun c ↦ u c + offset c

theorem shift_preserves : MeasurePreserving shift phaseLaw phaseLaw := by
  have hp (c : Label) := measurePreserving_add_right
    (AddCircle.haarAddCircle (T := (1 : ℝ))) (offset c)
  refine ⟨Measurable.of_eval fun c ↦ (hp c).measurable.comp (measurable_pi_apply c), ?_⟩
  unfold shift phaseLaw
  rw [Measure.infinitePi_map_pi _ (fun c ↦ (hp c).measurable)]
  simp_rw [fun c ↦ (hp c).map_eq]

def wave (k : ℕ) (u : AddCircle (1 : ℝ)) : ℝ :=
  (Complex.exp (-(3*π/4 : ℝ) * Complex.I) * fourier (k : ℤ) u).re

theorem wave_coe (k : ℕ) (t : ℝ) :
    wave k (t : AddCircle (1 : ℝ)) = Real.cos (2*π*k*t-3*π/4) := by
  rw [wave, fourier_coe_apply, ← Complex.exp_add, ← Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast
  ring

private theorem character_half (k : ℕ) (u : AddCircle (1 : ℝ)) :
    fourier (k : ℤ) (u + ((1/2 : ℝ) : AddCircle (1 : ℝ))) =
      (-1 : ℂ)^k * fourier (k : ℤ) u := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [fourier_add, fourier_add, ih, pow_succ]
    have h := fourier_add_half_inv_index (n := (1 : ℤ)) one_ne_zero
      (show (0 : ℝ) < 1 by norm_num) u
    simp only [Int.cast_one, div_one] at h
    rw [h]; ring

theorem wave_half (k : ℕ) (u : AddCircle (1 : ℝ)) :
    wave k (u + ((1/2 : ℝ) : AddCircle (1 : ℝ))) =
      (-1 : ℝ)^k * wave k u := by
  unfold wave
  rw [character_half, mul_left_comm]
  rw [show (-1 : ℂ)^k = (((-1 : ℝ)^k : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul]

def label (m : ℕ) (h : 1 < radical m) : Label := ⟨radical m,h,(parts_spec m).2.1⟩
def centeredWave (m : ℕ) (u : Phases) : ℝ :=
  if h : 1 < radical m then wave (harmonic m) (u (label m h)) else 0
def weight (n : ℕ) : ℝ := (r₂ n : ℝ) * (n : ℝ)^(-(3/4 : ℝ)) / π
def b : ℝ := (2 : ℝ)^(-(3/4 : ℝ))
def term (a n : ℕ) (u : Phases) : ℝ := weight n * centeredWave (a*n) u
def centeredPrefix (a H : ℕ) (u : Phases) := ∑ i ∈ Finset.range H, term a (i+1) u
def oddPrefix (H : ℕ) (u : Phases) :=
  ∑ i ∈ Finset.range H, if Odd (i+1) then term 1 (i+1) u else 0

theorem weight_double (n : ℕ) : weight (2*n) = b * weight n := by
  simp only [weight, b, r₂_double, Nat.cast_mul, Nat.cast_ofNat]
  rw [Real.mul_rpow (by norm_num) (by positivity)]; ring

theorem term_double (n : ℕ) (u : Phases) : term 1 (2*n) u = b * term 2 n u := by
  simp [term, weight_double, mul_assoc]

theorem finite_split (H : ℕ) (u : Phases) :
    centeredPrefix 1 H u = b * centeredPrefix 2 (H/2) u + oddPrefix H u := by
  induction H with
  | zero => simp [centeredPrefix, oddPrefix]
  | succ H ih =>
    simp only [centeredPrefix, oddPrefix, Finset.sum_range_succ] at ih ⊢
    rw [ih]
    by_cases h : Odd (H+1)
    · rw [ite_eq_left h, show (H+1)/2 = H/2 by obtain ⟨j,hj⟩ := h; omega]; ring
    · have h' : (H+1)/2 = H/2+1 := by rw [Nat.odd_iff] at h; omega
      simp only [h, ↓reduceIte, h', Finset.sum_range_succ]
      have h'' : H+1 = 2*(H/2+1) := by omega
      rw [show term 1 (H+1) u = b * term 2 (H/2+1) u by
        conv_lhs => rw [h'']
        exact term_double _ _]; ring

theorem centeredWave_shift_odd {m : ℕ} (hm : Odd m) (u : Phases) :
    centeredWave m (shift u) = -centeredWave m u := by
  unfold centeredWave
  split_ifs with h
  · have hp := (parts_spec m).1
    rw [← hp, sq, Nat.odd_mul, Nat.odd_mul] at hm
    simp only [shift, offset, label, hm.2, ↓reduceIte, wave_half, hm.1.1.neg_one_pow, neg_one_mul]
  · simp

theorem centeredWave_shift_even {m : ℕ} (hm : Even m) (u : Phases) :
    centeredWave m (shift u) = centeredWave m u := by
  unfold centeredWave
  split_ifs with h
  · by_cases hc : Odd (radical m)
    · have hk : Even (harmonic m) := by
        rw [← (parts_spec m).1, sq, Nat.even_mul, Nat.even_mul] at hm
        exact (hm.resolve_right (Nat.not_even_iff_odd.mpr hc)).elim id id
      simp only [shift, offset, label, hc, ↓reduceIte, wave_half, hk.neg_one_pow, one_mul]
    · simp [shift, offset, label, hc]
  · rfl

theorem evenPrefix_shift (j H : ℕ) (u : Phases) :
    centeredPrefix (2*j) H (shift u) = centeredPrefix (2*j) H u := by
  apply Finset.sum_congr rfl
  intro i _
  simp only [term, centeredWave_shift_even (show Even (2*j*(i+1)) from
    ⟨j*(i+1), by ring⟩)]

theorem oddPrefix_shift (H : ℕ) (u : Phases) : oddPrefix H (shift u) = -oddPrefix H u := by
  unfold oddPrefix
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Odd (i+1) <;> simp [h, term, centeredWave_shift_odd]

end CommonPrime
