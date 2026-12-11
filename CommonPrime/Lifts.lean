module

public import CommonPrime.RootAverage

@[expose] public section
namespace CommonPrime.Census
open Finset

/-- Count the integers in the symmetric lift window by quotient, residue and sign. -/
theorem lift_card (b V : ℕ) (D : ℤ) (hb : b ≠ 0) (s : Finset ℤ)
    (hs : ∀ v ∈ s, v.natAbs ≤ V ∧ v^2 ≡ D [ZMOD (b:ℤ)]) :
    s.card ≤ 2*(V/b+1)*rootsMod b D := by
  let R := (range b).filter (fun (t : ℕ) ↦ (t:ℤ)^2 ≡ D [ZMOD (b:ℤ)])
  let key := fun v : ℤ ↦ ((decide (v < 0),v.natAbs/b),v.natAbs%b)
  have he := card_le_card_of_injOn (s := s) (t := ((univ : Finset Bool) ×ˢ range (V/b+1)) ×ˢ R) key
  suffices hh : s.card ≤ (((univ : Finset Bool) ×ˢ range (V/b+1)) ×ˢ R).card by
    simpa [R,rootsMod,card_product] using hh
  apply he
  · intro v hv
    obtain ⟨hl,hm⟩ := hs v hv
    apply mem_product.mpr
    refine ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hl))⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hb)),?_⟩⟩
    have hh : ((v.natAbs%b:ℕ):ℤ) ≡ (v.natAbs:ℤ) [ZMOD (b:ℤ)] :=
      Int.natCast_modEq_iff.mpr (by simp [Nat.ModEq])
    have hh' : (v.natAbs:ℤ)^2 = v^2 := by rw [Int.natCast_natAbs,sq_abs]
    exact (hh.pow 2).trans (hh' ▸ hm)
  · intro u _ v _ h
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp h
    obtain ⟨hs,hq⟩ := Prod.ext_iff.mp h₁
    change u.natAbs/b = v.natAbs/b at hq
    change u.natAbs%b = v.natAbs%b at h₂
    have hv := Nat.mod_add_div u.natAbs b
    rw [hq,h₂,Nat.mod_add_div] at hv
    change decide (u < 0) = decide (v < 0) at hs
    by_cases hu : u < 0 <;> by_cases hw : v < 0 <;> simp [hu,hw] at hs
    all_goals omega

/-- A fixed positive nearest integer. The input may contain either sign of the original
radical sum and arbitrary weights may still be recovered by reindex_weight. -/
theorem pair_window_card (a j V N : ℕ) (ha : 0 < a) (hj : 0 < j) (pairs : Finset (ℤ × ℤ))
    (hw : ∀ p ∈ pairs, (v a j p.1 p.2).natAbs ≤ V ∧ discriminant a j p.1 p.2 ≠ 0 ∧
      (discriminant a j p.1 p.2).natAbs ≤ N) :
    let b := 4*a*j^2
    pairs.card ≤ 2*(V/b+1)*(8*N*b.divisors.card^2) := by
  classical
  let b := 4*a*j^2
  have hb : b ≠ 0 := by dsimp [b]; positivity
  let key := fun p : ℤ × ℤ ↦ (v a j p.1 p.2,discriminant a j p.1 p.2)
  let keys := pairs.image key
  let fibers := fun D : ℤ ↦ (keys.filter (fun q ↦ q.2 = D)).image Prod.fst
  have hcard (D : ℤ) : (fibers D).card ≤ 2*(V/b+1)*rootsMod b D := by
    apply lift_card _ _ _ hb
    intro w hw'
    obtain ⟨⟨v',d⟩,hq,rfl⟩ := mem_image.mp hw'
    have hk : (v',d) ∈ keys := (mem_filter.mp hq).1
    have hD : d = D := (mem_filter.mp hq).2
    subst D
    obtain ⟨p,hp,he⟩ := mem_image.mp hk
    have hv := congrArg Prod.fst he
    have hd := congrArg Prod.snd he
    dsimp [key] at hv hd
    rw [← hv,← hd]
    exact ⟨(hw p hp).1,by simpa [b] using root_congruence (a:ℤ) (j:ℤ) p.1 p.2⟩
  let row := fun D : ℤ ↦ (fibers D) ×ˢ {D}
  have sub : keys ⊆ (range N).biUnion (fun i ↦ row ((i:ℤ)+1) ∪ row (-((i:ℤ)+1))) := by
    rintro ⟨w,D⟩ hq
    obtain ⟨p,hp,he⟩ := mem_image.mp hq
    have hd := congrArg Prod.snd he
    dsimp [key] at hd
    obtain ⟨_,hne,hu⟩ := hw p hp
    rw [hd] at hne hu
    have hrow : (w,D) ∈ row D := mem_product.mpr ⟨mem_image.mpr
      ⟨(w,D),mem_filter.mpr ⟨hq,rfl⟩,rfl⟩,mem_singleton_self _⟩
    apply mem_biUnion.mpr
    refine ⟨D.natAbs-1,mem_range.mpr (by omega),?_⟩
    by_cases h : 0 < D
    · exact mem_union_left _ ((show ((D.natAbs-1:ℕ):ℤ)+1 = D by omega) ▸ hrow)
    · exact mem_union_right _ ((show -(((D.natAbs-1:ℕ):ℤ)+1) = D by omega) ▸ hrow)
  have hr (D : ℤ) : (row D).card ≤ 2*(V/b+1)*rootsMod b D := by simpa [row] using hcard D
  change pairs.card ≤ 2*(V/b+1)*(8*N*b.divisors.card^2)
  calc
    _ = keys.card := (card_image_of_injective _ (key_injective a j (by exact_mod_cast ha.ne') (by exact_mod_cast hj.ne'))).symm
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_biUnion_le
    _ ≤ ∑ i ∈ range N, 2*(V/b+1)*(rootsMod b (i+1) + rootsMod b (-(i+1))) := by
      apply sum_le_sum; intro i _; rw [mul_add]
      exact (card_union_le _ _).trans (Nat.add_le_add (hr _) (hr _))
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (signed_root_average b hb N)

/-- Appendix A.3 at a fixed positive nearest integer, for the actual radical windows.
K bounds the scaled roots. The second alternative orders a nonzero difference. -/
theorem radical_pair_count (a j : ℕ) {K u : ℝ} (ha : 0 < a) (hj : 0 < j) (hK : 1 ≤ K)
    (hu : 0 < u) (hu' : u ≤ 1/4) (pairs : Finset (ℕ × ℕ))
    (h : ∀ p ∈ pairs, Real.sqrt (a*p.1) ≤ K ∧ Real.sqrt (a*p.2) ≤ K ∧
      ¬ IsSquare (a*p.2) ∧ (|Real.sqrt (a*p.1)+Real.sqrt (a*p.2)-j| ≤ u ∨
      p.2 < p.1 ∧ |Real.sqrt (a*p.1)-Real.sqrt (a*p.2)-j| ≤ u)) :
    let b := 4*a*j^2
    pairs.card ≤ 2*(⌊7*(j:ℝ)*K⌋₊/b+1)*(8*⌊75*(j:ℝ)*K^2*u⌋₊*b.divisors.card^2) := by
  let f := fun (p : ℕ × ℕ) ↦ ((p.1:ℤ),(p.2:ℤ))
  have hi : Function.Injective f := by
    rintro ⟨m,n⟩ ⟨m',n'⟩ hh
    obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp hh
    dsimp [f] at h₁ h₂
    exact Prod.ext (by exact_mod_cast h₁) (by exact_mod_cast h₂)
  rw [← card_image_of_injective pairs hi]
  apply pair_window_card _ _ _ _ ha hj
  intro q hq; obtain ⟨⟨m,n⟩,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨hm,hn,hs,hnear⟩ := h (m,n) hp
  have hh := hnear.imp_right And.right
  have hj' : 1 ≤ (j:ℤ) := by exact_mod_cast hj
  have hv := key_window (a := a) (j := (j:ℤ)) hj' hK hu.le (by linarith) hm hn (by simpa using hh)
  have hd := discriminant_window (a := a) (j := (j:ℤ)) hj' hK hu.le (by linarith) hm hn (by simpa using hh)
  have hcast (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
  exact ⟨Nat.le_floor (by simpa [f,hcast] using hv),
    discriminant_ne_zero (a := a) (j := (j:ℤ)) (by omega) hs,
    Nat.le_floor (by simpa [f,hcast] using hd)⟩

/-- At nearest integer zero, index the ordered differences by n and m−n−1. -/
theorem zero_pair_count (a M : ℕ) {K u : ℝ} (ha : 0 < a) (pairs : Finset (ℕ × ℕ))
    (h : ∀ p ∈ pairs, p.2 ≤ M ∧ p.2 < p.1 ∧ Real.sqrt (a*p.1) ≤ K ∧
      Real.sqrt (a*p.2) ≤ K ∧ Real.sqrt (a*p.1)-Real.sqrt (a*p.2) ≤ u) :
    pairs.card ≤ (M+1)*⌊2*K*u/a⌋₊ := by
  let f := fun (p : ℕ × ℕ) ↦ (p.2,p.1-p.2-1)
  have hh := card_le_card_of_injOn (s := pairs) (t := range (M+1) ×ˢ range ⌊2*K*u/a⌋₊) f
  rw [← card_range (M+1), ← card_range ⌊2*K*u/a⌋₊, ← card_product]
  apply hh
  · intro p hp
    obtain ⟨hb,hmn,hm,hn,hnear⟩ := h p hp
    have hg := (zero_gap hmn hm hn hnear).2
    have hd : p.1-p.2 ≤ ⌊2*K*u/a⌋₊ := Nat.le_floor (by
      rw [Nat.cast_sub hmn.le,le_div_iff₀ (by exact_mod_cast ha : (0:ℝ) < a),mul_comm]
      exact hg)
    exact mem_product.mpr ⟨mem_range.mpr (by change p.2 < M+1; omega),mem_range.mpr (by dsimp [f]; omega)⟩
  · rintro ⟨m,n⟩ hp ⟨m',n'⟩ hp' he
    have hm := (h _ hp).2.1
    have hm' := (h _ hp').2.1
    obtain ⟨hn,hd⟩ := Prod.ext_iff.mp he
    dsimp [f] at hn hd hm hm'
    exact Prod.ext (by omega) hn

end CommonPrime.Census
