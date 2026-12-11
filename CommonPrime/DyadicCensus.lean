module

public import CommonPrime.Lifts
public import CommonPrime.DivisorEstimate
public import CommonPrime.SplitPrime

@[expose] public section
noncomputable section
namespace CommonPrime.Census
open Finset
open scoped Real

/-- Uniform real estimate for a single positive nearest integer j, leaving the
divisor factor visible. Both square-root signs are covered. -/
theorem row_estimate (a j : ℕ) {R u : ℝ} (ha : 0 < a) (hj : 0 < j) (hR : 1 ≤ R)
    (hjR : (j:ℝ) ≤ 3*R) (hu : 0 < u) (hu' : u ≤ 1/4) (pairs : Finset (ℕ × ℕ))
    (h : ∀ p ∈ pairs, Real.sqrt (a*p.1) ≤ R ∧ Real.sqrt (a*p.2) ≤ R ∧
      ¬ IsSquare (a*p.2) ∧ (|Real.sqrt (a*p.1)+Real.sqrt (a*p.2)-j| ≤ u ∨
      p.2 < p.1 ∧ |Real.sqrt (a*p.1)-Real.sqrt (a*p.2)-j| ≤ u)) :
    let b := 4*a*j^2
    (pairs.card:ℝ) ≤ 12000*R^3*u*(b.divisors.card:ℝ)^2 := by
  let b := 4*a*j^2
  let V := ⌊7*(j:ℝ)*R⌋₊
  let N := ⌊75*(j:ℝ)*R^2*u⌋₊
  let q := V/b
  have hb : 0 < b := by dsimp [b]; positivity
  have hnj : j^2 ≤ b := by dsimp [b]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hq : q*j^2 ≤ V := (Nat.mul_le_mul_left q hnj).trans (Nat.div_mul_le_self V b)
  have hv : (V:ℝ) ≤ 7*j*R := Nat.floor_le (by positivity)
  have hN : (N:ℝ) ≤ 75*j*R^2*u := Nat.floor_le (by positivity)
  have hq' : (q:ℝ)*(j:ℝ)^2 ≤ (V:ℝ) := by exact_mod_cast hq
  have hpos : (0:ℝ) < j := by exact_mod_cast hj
  have hh : (q:ℝ)*j ≤ 7*R := by
    apply (mul_le_mul_iff_left₀ hpos).mp
    nlinarith only [hq',hv]
  have hrow := radical_pair_count a j ha hj hR hu hu' pairs h
  change pairs.card ≤ 2*(q+1)*(8*N*b.divisors.card^2) at hrow
  have he : (pairs.card:ℝ) ≤ 2*((q:ℝ)+1)*(8*(N:ℝ)*(b.divisors.card:ℝ)^2) := by exact_mod_cast hrow
  change (pairs.card:ℝ) ≤ 12000*R^3*u*(b.divisors.card:ℝ)^2
  calc
    _ ≤ _ := he
    _ ≤ 2*((q:ℝ)+1)*(8*(75*j*R^2*u)*(b.divisors.card:ℝ)^2) := by gcongr
    _ = 1200*(((q:ℝ)+1)*j)*(R^2*u*(b.divisors.card:ℝ)^2) := by ring
    _ ≤ 1200*(10*R)*(R^2*u*(b.divisors.card:ℝ)^2) := by
      have hnum : ((q:ℝ)+1)*j ≤ 10*R := by nlinarith only [hh,hjR]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (by norm_num)) (by positivity)
    _ = _ := by ring

/-- The arithmetic estimate applies to the actual signed and ordered disk weights. -/
theorem r₂_le_four_divisors {n : ℕ} (hn : n ≠ 0) : r₂ n ≤ 4*n.divisors.card := by
  rw [r₂_factorization n hn,Nat.card_divisors hn,Nat.prod_factorization_eq_prod_primeFactors]
  apply Nat.mul_le_mul_left
  apply prod_le_prod; intro p _
  unfold localCount; split_ifs <;> omega

def inRow (a j : ℕ) (u : ℝ) (p : ℕ × ℕ) : Prop :=
  |Real.sqrt (a*p.1)+Real.sqrt (a*p.2)-j| ≤ u ∨
    p.2 < p.1 ∧ |Real.sqrt (a*p.1)-Real.sqrt (a*p.2)-j| ≤ u

/-- All nearest integers at once, with a uniform divisor bound for this block. -/
theorem block_card (a : ℕ) {R u T : ℝ} (ha : 0 < a) (hR : 1 ≤ R) (hu : 0 < u)
    (hu' : u ≤ 1/4) (hT : 1 ≤ T)
    (hdiv : ∀ j : ℕ, 0 < j → (j:ℝ) ≤ 3*R → ((4*a*j^2).divisors.card:ℝ) ≤ T)
    (pairs : Finset (ℕ × ℕ))
    (h : ∀ p ∈ pairs, Real.sqrt (a*p.1) ≤ R ∧ Real.sqrt (a*p.2) ≤ R ∧
      1 ≤ Real.sqrt (a*p.2) ∧ ¬ IsSquare (a*p.2) ∧ ∃ j, inRow a j u p) :
    (pairs.card:ℝ) ≤ 36004*R^4*u*T^2 := by
  classical
  let row := fun j ↦ pairs.filter (inRow a j u)
  let J := ⌊3*R⌋₊
  have hJ : (J:ℝ) ≤ 3*R := Nat.floor_le (by positivity)
  have sub : pairs ⊆ (range (J+1)).biUnion row := by
    intro p hp
    obtain ⟨hm,hn,_,_,j,hj⟩ := h p hp
    refine mem_biUnion.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)),mem_filter.mpr ⟨hp,hj⟩⟩
    rcases hj with hh | ⟨_,hh⟩ <;> rw [abs_le] at hh
    · linarith
    · linarith [Real.sqrt_nonneg ((a:ℝ)*p.2)]
  have hh (j : ℕ) (hj : j ∈ range J) : ((row (j+1)).card:ℝ) ≤ 12000*R^3*u*T^2 := by
    have hj' : ((j+1:ℕ):ℝ) ≤ 3*R :=
      (show ((j+1:ℕ):ℝ) ≤ J by exact_mod_cast mem_range.mp hj).trans hJ
    have he := row_estimate a (j+1) ha (Nat.succ_pos _) hR hj' hu hu' (row (j+1)) (by
      intro p hp
      obtain ⟨hm,hn,_,hs,_⟩ := h p (mem_filter.mp hp).1
      exact ⟨hm,hn,hs,(mem_filter.mp hp).2⟩)
    exact he.trans (by gcongr; exact hdiv _ (by omega) hj')
  have hz : ((row 0).card:ℝ) ≤ 4*R^3*u := by
    let M := ⌊R^2⌋₊
    let N := ⌊2*R*u/a⌋₊
    have hc := zero_pair_count a M ha (row 0) (K := R) (u := u) (by
      intro p hp
      obtain ⟨hm,hn,hl,_,_⟩ := h p (mem_filter.mp hp).1
      have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
      have hpN := Real.sq_sqrt (by positivity : 0 ≤ (a:ℝ)*p.2)
      have huN : (p.2:ℝ) ≤ R^2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hn 2
        nlinarith only [hsq,hpN,mul_nonneg (by linarith : 0 ≤ (a:ℝ)-1) (Nat.cast_nonneg p.2)]
      have hrow := (mem_filter.mp hp).2
      rcases hrow with hs|⟨hlt,hs⟩
      · simp only [Nat.cast_zero,sub_zero] at hs
        linarith [le_abs_self (Real.sqrt (a*p.1)+Real.sqrt (a*p.2)),Real.sqrt_nonneg ((a:ℝ)*p.1)]
      · exact ⟨Nat.le_floor huN,hlt,hm,hn,by simpa using (le_abs_self _).trans hs⟩)
    change (row 0).card ≤ (M+1)*N at hc
    have hM : (M:ℝ) ≤ R^2 := Nat.floor_le (sq_nonneg _)
    have hN : (N:ℝ) ≤ 2*R*u := (Nat.floor_le (by positivity)).trans (div_le_self (by positivity) (by exact_mod_cast ha))
    calc
      _ ≤ ((M:ℝ)+1)*(N:ℝ) := by exact_mod_cast hc
      _ ≤ (2*R^2)*(2*R*u) := by gcongr; nlinarith [sq_nonneg (R-1)]
      _ = _ := by ring
  have hc := (card_le_card sub).trans card_biUnion_le
  rw [sum_range_succ'] at hc
  have hp : (pairs.card:ℝ) ≤ (∑ j ∈ range J, ((row (j+1)).card:ℝ))+(row 0).card := by exact_mod_cast hc
  have hs : (∑ j ∈ range J, ((row (j+1)).card:ℝ)) ≤ J*(12000*R^3*u*T^2) := by
    simpa using sum_le_sum hh
  have ht : 4*R^3*u ≤ 4*R^4*u*T^2 := by
    have hpos : 1 ≤ R*T^2 := one_le_mul_of_one_le_of_one_le hR (one_le_pow₀ hT)
    calc
      _ = 4*R^3*u*1 := by ring
      _ ≤ 4*R^3*u*(R*T^2) := by gcongr
      _ = _ := by ring
  calc
    _ ≤ _ := hp
    _ ≤ 3*R*(12000*R^3*u*T^2)+4*R^4*u*T^2 :=
      add_le_add (hs.trans (by gcongr)) (hz.trans ht)
    _ = _ := by ring

private theorem weight_dyadic {δ C K : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hc : ∀ n : ℕ, n ≠ 0 → (n.divisors.card:ℝ) ≤ C*(n:ℝ)^δ) (hK : 1 ≤ K)
    {n : ℕ} (hl : K < Real.sqrt n) (hu : Real.sqrt n ≤ 2*K) :
    weight n ≤ (4*C*4^δ/Real.pi)*K^(2*δ-3/2) := by
  have hn : n ≠ 0 := by rintro rfl; norm_num at hl; linarith
  have hK' : 0 < K := by linarith
  have hnl : K^2 ≤ (n:ℝ) := (pow_le_pow_left₀ hK'.le hl.le 2).trans_eq (Real.sq_sqrt (Nat.cast_nonneg _))
  have hnu : (n:ℝ) ≤ 4*K^2 := by
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n),pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2]
  have hr : (r₂ n:ℝ) ≤ 4*n.divisors.card := by exact_mod_cast r₂_le_four_divisors hn
  calc
    weight n ≤ 4*(C*(4*K^2)^δ)*(K^2)^(-(3/4:ℝ))/Real.pi := by
      unfold weight
      apply div_le_div_of_nonneg_right _ Real.pi_pos.le
      apply mul_le_mul
      · exact hr.trans (mul_le_mul_of_nonneg_left ((hc _ hn).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hnu hδ.le) hC)) (by norm_num))
      · exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hK') hnl (by norm_num)
      · positivity
      · positivity
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg K)]
      simp only [← Real.rpow_natCast_mul hK'.le]
      rw [show 2*δ-3/2 = (2:ℕ)*δ+(2:ℕ)*(-(3/4:ℝ)) by push_cast; ring,Real.rpow_add hK']
      ring

/-- Uniform weighted bound for a finite selection of sum and ordered-difference pairs.
Every admissible nearest integer is included, with no distinctness condition on sums. -/
theorem weighted_block (a : ℕ) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K u : ℝ), 1 ≤ K → 0 < u → u ≤ 1/4 → ∀ pairs : Finset (ℕ × ℕ),
      (∀ p ∈ pairs, K < Real.sqrt p.1 ∧ Real.sqrt p.1 ≤ 2*K ∧
        K < Real.sqrt p.2 ∧ Real.sqrt p.2 ≤ 2*K ∧ ¬ IsSquare (a*p.2) ∧ ∃ j, inRow a j u p) →
      (∑ p ∈ pairs, weight p.1*weight p.2) ≤ B*K^(1+η)*u := by
  let δ := η/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hc⟩ := divisor_subpower hδ
  let L : ℝ := 2*a
  let Q : ℝ := 4*a*(3*L)^2
  let T := 1+C*Q^δ
  let W := 4*C*4^δ/Real.pi
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hT : 1 ≤ T := by dsimp [T]; linarith [mul_nonneg hC (Real.rpow_nonneg hQ δ)]
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨36004*L^4*T^2*W^2,by positivity,?_⟩
  intro K u hK hu hu' pairs h
  have hK' : 0 < K := by linarith
  let R := L*K
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hL hK
  have hX : 1 ≤ K^(2*δ) := Real.one_le_rpow hK (by positivity)
  have hc' := block_card a ha hR hu hu' (one_le_mul_of_one_le_of_one_le hT hX) (by
    intro j hj hjR
    let b := 4*a*j^2
    have hb : b ≠ 0 := by dsimp [b]; positivity
    have hbase : (b:ℝ) ≤ Q*K^2 := by
      dsimp [b,Q]; push_cast
      calc
        _ ≤ 4*(a:ℝ)*(3*R)^2 := by gcongr
        _ = _ := by dsimp [R]; ring
    calc
      _ ≤ C*(b:ℝ)^δ := hc _ hb
      _ ≤ C*(Q*K^2)^δ := by gcongr
      _ ≤ T*K^(2*δ) := by
        rw [Real.mul_rpow hQ (sq_nonneg K),← Real.rpow_natCast_mul hK'.le]
        dsimp [T]; nlinarith only [Real.rpow_nonneg hK'.le (2*δ)]) pairs (by
    intro p hp
    obtain ⟨hm,hM,hn,hN,hs,hj⟩ := h p hp
    have hsmall : 1 ≤ Real.sqrt a := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    have hbig : Real.sqrt a ≤ (a:ℝ) := Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg ((a:ℝ)-1)]⟩
    simp only [Real.sqrt_mul (Nat.cast_nonneg a)]
    have hb (n : ℕ) (hh : Real.sqrt n ≤ 2*K) : Real.sqrt a*Real.sqrt n ≤ R := by
      calc
        _ ≤ (a:ℝ)*(2*K) := mul_le_mul hbig hh (by positivity) (by positivity)
        _ = _ := by dsimp [R,L]; ring
    exact ⟨hb _ hM,hb _ hN,one_le_mul_of_one_le_of_one_le hsmall (hK.trans hn.le),hs,hj⟩)
  have he : K^4*(K^(2*δ))^2*(K^(2*δ-3/2))^2 = K^(1+η) := by
    rw [← Real.rpow_mul_natCast hK'.le,← Real.rpow_mul_natCast hK'.le,
      ← Real.rpow_natCast K 4,← Real.rpow_add hK',← Real.rpow_add hK']
    congr 1; dsimp [δ]; ring
  calc
    _ ≤ ∑ _ ∈ pairs, (W*K^(2*δ-3/2))^2 := by
      apply sum_le_sum; intro p hp
      obtain ⟨hm,hM,hn,hN,_,_⟩ := h p hp
      rw [sq]; exact mul_le_mul (weight_dyadic hδ hC hc hK hm hM) (weight_dyadic hδ hC hc hK hn hN)
        (weight_nonneg _) (by positivity)
    _ = (pairs.card:ℝ)*(W*K^(2*δ-3/2))^2 := by simp
    _ ≤ (36004*R^4*u*(T*K^(2*δ))^2)*(W*K^(2*δ-3/2))^2 :=
      mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
    _ = (36004*L^4*T^2*W^2)*(K^4*(K^(2*δ))^2*(K^(2*δ-3/2))^2)*u := by dsimp [R]; ring
    _ = _ := by rw [he]

def closeToInteger (x u : ℝ) : Prop := ∃ j : ℤ, |x-(j:ℝ)| ≤ u

private theorem close_neg {x u : ℝ} (h : closeToInteger x u) : closeToInteger (-x) u := by
  obtain ⟨j,hj⟩ := h
  exact ⟨-j,by rw [Int.cast_neg,show -x- -(j:ℝ) = -(x-(j:ℝ)) by ring,abs_neg]; exact hj⟩

private theorem positive_witness {x u : ℝ} (hx : 0 ≤ x) (hu : u ≤ 1/4) (h : closeToInteger x u) :
    ∃ j : ℕ, |x-(j:ℝ)| ≤ u := by
  obtain ⟨j,hj⟩ := h
  have hn : 0 ≤ j := by
    by_contra! h
    have hh : (j:ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    linarith [le_abs_self (x-j)]
  have he : (j.toNat:ℝ) = (j:ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  exact ⟨j.toNat,by rw [he]; exact hj⟩

def lambda (a n : ℕ) := Real.sqrt ((a:ℝ)*n)
def rawWeight (n : ℕ) := (r₂ n:ℝ)*(n:ℝ)^(-(3/4:ℝ))
def blockIndices (a : ℕ) (K : ℝ) : Finset ℕ := by
  classical
  exact (range (⌊4*K^2⌋₊+1)).filter (fun n ↦ K < Real.sqrt n ∧ Real.sqrt n ≤ 2*K ∧ ¬ IsSquare (a*n))

theorem mem_blockIndices {a n : ℕ} {K : ℝ} :
    n ∈ blockIndices a K ↔ K < Real.sqrt n ∧ Real.sqrt n ≤ 2*K ∧ ¬ IsSquare (a*n) := by
  classical
  rw [blockIndices,mem_filter]; refine and_iff_right_of_imp ?_
  rintro ⟨_,hh,_⟩
  apply mem_range.mpr; apply Nat.lt_succ_of_le; apply Nat.le_floor
  nlinarith only [Real.sq_sqrt (Nat.cast_nonneg n),pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2]

def sumPairs (a : ℕ) (K u : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((blockIndices a K) ×ˢ (blockIndices a K)).filter
    (fun p ↦ closeToInteger (lambda a p.1 + lambda a p.2) u)

def diffPairs (a : ℕ) (K u : ℝ) : Finset (ℕ × ℕ) := by
  classical
  exact ((blockIndices a K) ×ˢ (blockIndices a K)).filter
    (fun p ↦ p.1 ≠ p.2 ∧ closeToInteger (lambda a p.1 - lambda a p.2) u)

/-- Appendix A.3, equation (census), with both ordered difference orientations,
the entire sum diagonal and the paper's original weights. -/
theorem weighted_census (a : ℕ) (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K u : ℝ), 1 ≤ K → 0 < u → u ≤ 1/4 →
      (∑ p ∈ diffPairs a K u, rawWeight p.1*rawWeight p.2) +
      (∑ p ∈ sumPairs a K u, rawWeight p.1*rawWeight p.2) ≤ C*K^(1+η)*u := by
  classical
  obtain ⟨B,hB,h⟩ := weighted_block a ha hη
  refine ⟨3*Real.pi^2*B,by positivity,?_⟩
  intro K u hK hu hu'
  let S := sumPairs a K u
  let D := diffPairs a K u
  let O := D.filter (fun p ↦ p.2 < p.1)
  let w := fun p : ℕ × ℕ ↦ weight p.1*weight p.2
  have hs : (∑ p ∈ S, w p) ≤ B*K^(1+η)*u := by
    apply h K u hK hu hu' S
    intro p hp
    obtain ⟨hh,hj⟩ := mem_filter.mp hp
    obtain ⟨hm,hn⟩ := mem_product.mp hh
    obtain ⟨h₁,h₂,_⟩ := mem_blockIndices.mp hm
    obtain ⟨h₃,h₄,h₅⟩ := mem_blockIndices.mp hn
    obtain ⟨j,hj⟩ := positive_witness (by unfold lambda; positivity) hu' hj
    exact ⟨h₁,h₂,h₃,h₄,h₅,j,Or.inl hj⟩
  have ho : (∑ p ∈ O, w p) ≤ B*K^(1+η)*u := by
    apply h K u hK hu hu' O
    intro p hp
    obtain ⟨hd,hlt⟩ := mem_filter.mp hp
    obtain ⟨hh,_,hj⟩ := mem_filter.mp hd
    obtain ⟨hm,hn⟩ := mem_product.mp hh
    obtain ⟨h₁,h₂,_⟩ := mem_blockIndices.mp hm
    obtain ⟨h₃,h₄,h₅⟩ := mem_blockIndices.mp hn
    have hl : lambda a p.2 ≤ lambda a p.1 := Real.sqrt_le_sqrt (by gcongr)
    obtain ⟨j,hj⟩ := positive_witness (sub_nonneg.mpr hl) hu' hj
    exact ⟨h₁,h₂,h₃,h₄,h₅,j,Or.inr ⟨hlt,hj⟩⟩
  have hswap {p : ℕ × ℕ} (hp : p ∈ D) : p.swap ∈ D := by
    obtain ⟨hh,hn,hc⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := mem_product.mp hh
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₂,h₁⟩,hn.symm,by simpa using close_neg hc⟩
  have hd : D = O ∪ O.image Prod.swap := by
    ext p; constructor
    · intro hp
      rcases lt_or_gt_of_ne (mem_filter.mp hp).2.1 with hlt | hlt
      · exact mem_union_right _ (mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨hswap hp,hlt⟩,Prod.swap_swap _⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,hlt⟩)
    · intro hp; rcases mem_union.mp hp with h | h
      · exact (mem_filter.mp h).1
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h; exact hswap (mem_filter.mp hq).1
  have hj : Disjoint O (O.image Prod.swap) := by
    apply disjoint_left.mpr
    intro p hp hi
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
    exact lt_asymm (mem_filter.mp hp).2 (mem_filter.mp hq).2
  have hd' : ∑ p ∈ D, w p = 2*∑ p ∈ O, w p := by
    rw [hd,sum_union hj,sum_image (fun _ _ _ _ h ↦ Prod.swap_injective h)]
    simp [w,mul_comm,two_mul]
  have hw (s : Finset (ℕ × ℕ)) :
      ∑ p ∈ s, rawWeight p.1*rawWeight p.2 = Real.pi^2*∑ p ∈ s, w p := by
    rw [mul_sum]; apply sum_congr rfl; intro p _
    change rawWeight p.1*rawWeight p.2 = Real.pi^2*((rawWeight p.1/Real.pi)*(rawWeight p.2/Real.pi))
    field_simp [Real.pi_ne_zero]
  rw [hw,hw]
  change Real.pi^2*(∑ p ∈ D,w p) + Real.pi^2*(∑ p ∈ S,w p) ≤ _
  rw [hd']
  nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg Real.pi),mul_le_mul_of_nonneg_left ho (sq_nonneg Real.pi)]

end CommonPrime.Census
