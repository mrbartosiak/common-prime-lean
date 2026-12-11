module

public import CommonPrime.Census
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.Divisors

@[expose] public section
namespace CommonPrime.Census
open Finset

/-- Summing over positive nonzero discriminants pays only one divisor count,
even if the pointwise root estimate uses the full gcd. -/
theorem sum_gcd_le (b N : ℕ) (hb : b ≠ 0) :
    ∑ i ∈ range N, b.gcd (i+1) ≤ N*b.divisors.card := by
  calc
    _ ≤ ∑ i ∈ range N, ∑ d ∈ b.divisors, if d ∣ i+1 then d else 0 := by
      apply sum_le_sum; intro i _
      have hg := Nat.gcd_dvd_right b (i+1)
      have hd := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left b (i+1),hb⟩
      exact (show b.gcd (i+1) = (if b.gcd (i+1) ∣ i+1 then b.gcd (i+1) else 0) by simp [hg]).trans_le
        (Finset.single_le_sum (f := fun d ↦ if d ∣ i+1 then d else 0) (fun _ _ ↦ Nat.zero_le _) hd)
    _ = ∑ d ∈ b.divisors, N/d*d := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← sum_filter, sum_const, Nat.card_multiples, nsmul_eq_mul]
      rfl
    _ ≤ ∑ _ ∈ b.divisors, N := sum_le_sum (fun d _ ↦ Nat.div_mul_le_self N d)
    _ = _ := by simp [Nat.mul_comm]

/-- Count actual square roots in the complete residue interval. -/
def rootsMod (b : ℕ) (D : ℤ) := ((range b).filter
  (fun (t : ℕ) ↦ (t:ℤ)^2 ≡ D [ZMOD (b:ℤ)])).card

theorem signed_root_average_of_pointwise (b : ℕ) (hb : b ≠ 0)
    (h : ∀ D : ℤ, D ≠ 0 → rootsMod b D ≤ 4*b.divisors.card*b.gcd D.natAbs) (N : ℕ) :
    ∑ i ∈ range N, (rootsMod b (i+1) + rootsMod b (-(i+1))) ≤ 8*N*b.divisors.card^2 := by
  calc
    _ ≤ ∑ i ∈ range N, 8*b.divisors.card*b.gcd (i+1) := by
      apply sum_le_sum; intro i _
      have hp := h ((i:ℤ)+1) (by omega)
      have hm := h (-((i:ℤ)+1)) (by omega)
      simp only [Int.natAbs_neg, ← Nat.cast_add_one, Int.natAbs_natCast] at hp hm
      nlinarith only [hp,hm]
    _ = 8*b.divisors.card*∑ i ∈ range N, b.gcd (i+1) := (mul_sum ..).symm
    _ ≤ 8*b.divisors.card*(N*b.divisors.card) :=
      Nat.mul_le_mul_left _ (sum_gcd_le b N hb)
    _ = _ := by ring

/-- Split the product of the difference and the sum of two roots into complementary moduli. -/
private theorem split_root {b t y : ℕ} {D : ℤ} (hb : b ≠ 0)
    (ht : (t:ℤ)^2 ≡ D [ZMOD (b:ℤ)]) (hy : (y:ℤ)^2 ≡ D [ZMOD (b:ℤ)]) :
    ∃ d ∈ b.divisors, (d:ℤ) ∣ (y:ℤ)-t ∧ ((b/d:ℕ):ℤ) ∣ (y:ℤ)+t := by
  have hh := Int.modEq_iff_dvd.mp (ht.trans hy.symm)
  rw [sq_sub_sq,mul_comm] at hh
  have hn := Int.natCast_dvd.mp hh
  rw [Int.natAbs_mul] at hn
  obtain ⟨d,e,hd,he,hb'⟩ := exists_dvd_and_dvd_of_dvd_mul hn
  have hdpos : 0 < d := by apply Nat.pos_of_ne_zero; intro hz; exact hb (by simpa [hz] using hb')
  have hdiv : b/d = e := by rw [hb',Nat.mul_div_cancel_left _ hdpos]
  refine ⟨d,Nat.mem_divisors.mpr ⟨⟨e,hb'⟩,hb⟩,?_,?_⟩
  · exact Int.natCast_dvd.mpr hd
  · rw [hdiv]; exact Int.natCast_dvd.mpr he

private def rootClass (b t d : ℕ) := (range b).filter (fun (y : ℕ) ↦
  (d:ℤ) ∣ (y:ℤ)-t ∧ ((b/d:ℕ):ℤ) ∣ (y:ℤ)+t)

private theorem class_card {b t d : ℕ} (hb : b ≠ 0) (hd : d ∈ b.divisors)
    {D : ℤ} (ht : (t:ℤ)^2 ≡ D [ZMOD (b:ℤ)]) :
    (rootClass b t d).card ≤ 2*b.gcd D.natAbs := by
  classical
  let e := b/d
  let g := d.gcd e
  let l := d.lcm e
  have hde : d*e = b := by rw [mul_comm]; exact Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd)
  have hgl : g*l = b := (Nat.gcd_mul_lcm d e).trans hde
  have hl : 0 < l := by apply Nat.pos_of_ne_zero; intro hz; exact hb (by simpa [hz] using hgl.symm)
  by_cases hn : (rootClass b t d).Nonempty
  · obtain ⟨y,hy⟩ := hn
    obtain ⟨_,hdy,hey⟩ := mem_filter.mp hy
    have hg₁ : (g:ℤ) ∣ (y:ℤ)-t :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left d e)) hdy
    have hg₂ : (g:ℤ) ∣ (y:ℤ)+t :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right d e)) hey
    have hgt : (g:ℤ) ∣ 2*(t:ℤ) := by convert dvd_sub hg₂ hg₁ using 1; ring
    have hgb : g ∣ b := ⟨l,hgl.symm⟩
    have hD₁ : (g:ℤ) ∣ D-(t:ℤ)^2 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hgb) (Int.modEq_iff_dvd.mp ht)
    have hD : (g:ℤ) ∣ 2*D := by
      convert dvd_add (dvd_mul_of_dvd_right hD₁ 2) (dvd_mul_of_dvd_left hgt (t:ℤ)) using 1; ring
    have hgD : g ∣ 2*D.natAbs := by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hD
    have hgcap : g ≤ 2*b.gcd D.natAbs := by
      have hh := Nat.dvd_gcd (hgb.trans (dvd_mul_left b 2)) hgD
      rw [Nat.gcd_mul_left] at hh
      exact Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hb))) hh
    apply le_trans _ hgcap
    simpa using (card_le_card_of_injOn (s := rootClass b t d) (t := range g)
      (fun z ↦ z/l) (fun z hz ↦ mem_range.mpr ((Nat.div_lt_iff_lt_mul hl).mpr
        (by rw [hgl]; exact mem_range.mp (mem_filter.mp hz).1))) (by
        intro u hu v hv heq
        obtain ⟨_,hu₁,hu₂⟩ := mem_filter.mp hu
        obtain ⟨_,hv₁,hv₂⟩ := mem_filter.mp hv
        have h₁ : (d:ℤ) ∣ (v:ℤ)-u := by convert dvd_sub hv₁ hu₁ using 1; ring
        have h₂ : (e:ℤ) ∣ (v:ℤ)-u := by convert dvd_sub hv₂ hu₂ using 1; ring
        have hm : u ≡ v [MOD l] := Nat.modEq_iff_dvd.mpr
          (Int.natCast_dvd.mpr (Nat.lcm_dvd (Int.natCast_dvd.mp h₁) (Int.natCast_dvd.mp h₂)))
        change u%l = v%l at hm
        change u/l = v/l at heq
        have h := Nat.mod_add_div u l
        rw [hm,heq,Nat.mod_add_div] at h
        exact h.symm))
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem root_count_le (b : ℕ) (hb : b ≠ 0) (D : ℤ) :
    rootsMod b D ≤ 2*b.divisors.card*b.gcd D.natAbs := by
  classical
  let R := (range b).filter (fun (y : ℕ) ↦ (y:ℤ)^2 ≡ D [ZMOD (b:ℤ)])
  change R.card ≤ _
  by_cases hr : R.Nonempty
  · obtain ⟨t,ht⟩ := hr
    have htt := (mem_filter.mp ht).2
    have hsub : R ⊆ b.divisors.biUnion (rootClass b t) := by
      intro y hy
      obtain ⟨d,hd,h₁,h₂⟩ := split_root hb htt (mem_filter.mp hy).2
      exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨(mem_filter.mp hy).1,h₁,h₂⟩⟩
    calc
      _ ≤ _ := card_le_card hsub
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ b.divisors, 2*b.gcd D.natAbs := sum_le_sum (fun d hd ↦ class_card hb hd htt)
      _ = _ := by simp; ring
  · simp [not_nonempty_iff_eq_empty.mp hr]

/-- Appendix A.3, both signs of every nonzero discriminant through N. -/
theorem signed_root_average (b : ℕ) (hb : b ≠ 0) (N : ℕ) :
    ∑ i ∈ range N, (rootsMod b (i+1) + rootsMod b (-(i+1))) ≤ 8*N*b.divisors.card^2 :=
  signed_root_average_of_pointwise b hb (fun D _ ↦ (root_count_le b hb D).trans
    (by gcongr; decide)) N

end CommonPrime.Census
