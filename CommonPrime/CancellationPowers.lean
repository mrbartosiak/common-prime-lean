module

public import CommonPrime.UpperRate
public import CommonPrime.DivisorEstimate

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open Real Filter
open scoped Topology

/-- All auxiliary powers are expressed in the one variable t = Z^(1/10000).
This keeps the strict power saving visible through the Type II square root. -/
def base (Z : ℕ) := (Z:ℝ)^(1/10000:ℝ)
def smallRadius (Z : ℕ) := ⌊base Z^5⌋₊

theorem base_pow (Z : ℕ) : base Z^10000 = Z := by
  rw [base,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]; norm_num

theorem base_atTop : Tendsto base atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10000)).comp (tendsto_natCast_atTop_atTop (R := ℝ))

private theorem floor_bounds (t : ℝ) (ht : 2 ≤ t) (k : ℕ) (hk : k ≠ 0) :
    0 < ⌊t^k⌋₊ ∧ (⌊t^k⌋₊:ℝ) ≤ t^k ∧ t^k ≤ 2*⌊t^k⌋₊ := by
  have hh : 2 ≤ t^k := ht.trans (le_self_pow₀ (by linarith) hk)
  have hc : 1 ≤ ⌊t^k⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hd := Nat.lt_floor_add_one (t^k)
  exact ⟨hc,Nat.floor_le (by positivity),by linarith⟩

/-- Optimizing the two elementary differencing lengths with room left
for the growing lower band, divisor coefficients, and logarithms. -/
theorem cancellation_powers {t K A L G N P : ℝ} (ht : 2 ≤ t)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hL : 0 ≤ L) (_hG : 0 ≤ G) (hN : 0 ≤ N)
    (hP : 1 ≤ P) (hK' : K ≤ P*t^30) (hA' : A ≤ P*t) (hL' : L ≤ P*t)
    (hG' : G ≤ P*t) (hN' : N ≤ 2*t^10000) :
    let U : ℝ := ⌊t^625⌋₊
    let d : ℝ := ⌊t^100⌋₊
    U*L + 2*L*K*U^4 + L*K*(U^2)^4 +
      G*(2*N*A*L*Real.sqrt (1/d+2*(K*d^3)/U)) ≤
      (P+3*P^2+4*P^3*Real.sqrt (2+4*P))*t^9960 := by
  let U : ℝ := ⌊t^625⌋₊
  let d : ℝ := ⌊t^100⌋₊
  have hu := floor_bounds t ht 625 (by decide)
  have hd := floor_bounds t ht 100 (by decide)
  have hU : 0 < U := by dsimp [U]; exact_mod_cast hu.1
  have hD : 0 < d := by dsimp [d]; exact_mod_cast hd.1
  have ht' : 1 ≤ t := by linarith
  have hT : 0 < t := by linarith
  have hP' : 0 ≤ P := by linarith
  have hnorm {i j : ℕ} (hij : i ≤ j) : t^i ≤ t^j := pow_le_pow_right₀ ht' hij
  have hd' : d ≤ t^100 := hd.2.1
  have hU' : U ≤ t^625 := hu.2.1
  have invd : 1/d ≤ 2/t^100 := by apply (div_le_div_iff₀ hD (by positivity)).mpr; linarith [hd.2.2]
  have opt : 2*(K*d^3)/U ≤ (4*P)/t^100 := by
    apply (div_le_div_iff₀ hU (by positivity)).mpr
    calc
      _ ≤ 2*((P*t^30)*(t^100)^3)*t^100 := by gcongr
      _ = 2*P*t^430 := by ring
      _ ≤ 2*P*t^625 := mul_le_mul_of_nonneg_left (hnorm (by decide)) (by positivity)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hu.2.2 hP']
  have hs : Real.sqrt (1/d+2*(K*d^3)/U) ≤ Real.sqrt (2+4*P)/t^50 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity),← pow_mul]
    norm_num only [Nat.reduceMul]
    rw [add_div]; exact add_le_add invd opt
  have h₁ : U*L ≤ P*t^9960 := by
    calc
      _ ≤ t^625*(P*t) := by gcongr
      _ = P*t^626 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnorm (by decide)) hP'
  have h₂ : 2*L*K*U^4 ≤ 2*P^2*t^9960 := by
    calc
      _ ≤ 2*(P*t)*(P*t^30)*(t^625)^4 := by gcongr
      _ = 2*P^2*t^2531 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnorm (by decide)) (by positivity)
  have h₃ : L*K*(U^2)^4 ≤ P^2*t^9960 := by
    calc
      _ ≤ (P*t)*(P*t^30)*((t^625)^2)^4 := by gcongr
      _ = P^2*t^5031 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnorm (by decide)) (by positivity)
  have h₄ : G*(2*N*A*L*Real.sqrt (1/d+2*(K*d^3)/U)) ≤ 4*P^3*Real.sqrt (2+4*P)*t^9960 := by
    calc
      _ ≤ (P*t)*(2*(2*t^10000)*(P*t)*(P*t)*(Real.sqrt (2+4*P)/t^50)) := by gcongr
      _ = 4*P^3*Real.sqrt (2+4*P)*t^9953 := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hnorm (by decide)) (by positivity)
  change U*L+_+_+_ ≤ _
  linarith only [h₁,h₂,h₃,h₄]

theorem mangoldt_parameters : ∃ P : ℝ, 1 ≤ P ∧ ∀ᶠ Z : ℕ in atTop, ∀ N : ℕ, 0 < N → N ≤ 2*Z →
    0 < ⌊base Z^625⌋₊ ∧ 0 < ⌊base Z^100⌋₊ ∧ ⌊base Z^100⌋₊ ≤ ⌊base Z^625⌋₊ ∧
    (∀ m ≤ 2*N, (m.divisors.card:ℝ) ≤ P*base Z) ∧
    Real.log (N+1) ≤ P*base Z ∧ ((Nat.log 2 N:ℝ)+1) ≤ P*base Z := by
  obtain ⟨C,hC,h⟩ := divisor_subpower (by norm_num : (0:ℝ) < 1/10000)
  let A := C*(4:ℝ)^(1/10000:ℝ)
  let P := max 10010 (max A (10010/Real.log 2+1))
  have p₁ : 10010 ≤ P := le_max_left .. 
  have p₂ : A ≤ P := (le_max_left ..).trans (le_max_right ..)
  have p₃ : 10010/Real.log 2+1 ≤ P := (le_max_right ..).trans (le_max_right ..)
  refine ⟨P,by linarith,?_⟩
  filter_upwards [base_atTop.eventually_ge_atTop 2,eventually_ge_atTop 1] with Z hz hZ
  intro N hN hNZ
  let t := base Z
  have ht : 2 ≤ t := hz
  have ht' : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have h₁ : (0:ℝ) < Z := by exact_mod_cast hZ
  have h₂ : (N:ℝ) ≤ 2*Z := by exact_mod_cast hNZ
  have h3 : Real.log (N+1) ≤ 10010*t := by
    have hh := Real.log_le_log (by positivity : 0 < (N:ℝ)+1) (show (N:ℝ)+1 ≤ 3*Z by
      have hh : (1:ℝ) ≤ Z := by exact_mod_cast hZ
      linarith)
    rw [Real.log_mul (by norm_num) h₁.ne',← base_pow Z,Real.log_pow] at hh
    have htL := Real.log_le_self ht0.le
    have hc := Real.log_le_self (by norm_num : (0:ℝ) ≤ 3)
    change _ ≤ Real.log 3+_*Real.log t at hh
    norm_num only [Nat.cast_ofNat] at hh
    linarith only [hh,htL,hc,ht]
  refine ⟨(floor_bounds t ht 625 (by decide)).1,(floor_bounds t ht 100 (by decide)).1,
    Nat.floor_le_floor (pow_le_pow_right₀ ht' (by decide)),?_,h3.trans (mul_le_mul_of_nonneg_right p₁ ht0.le),?_⟩
  · intro m hm
    rcases Nat.eq_zero_or_pos m with rfl | hm'
    · simpa using (mul_nonneg (by linarith : 0 ≤ P) ht0.le)
    have hmul : (m:ℝ) ≤ 4*Z := by exact_mod_cast (show m ≤ 4*Z by omega)
    apply (h m hm'.ne').trans
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg m) hmul (by norm_num : (0:ℝ) ≤ 1/10000)) hC).trans
    rw [Real.mul_rpow (by norm_num) h₁.le]
    change C*(_*t) ≤ P*t
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right p₂ ht0.le
  · have hh := Real.natLog_le_logb N 2
    rw [Real.logb] at hh
    norm_num only [Nat.cast_ofNat] at hh
    have hNlog : Real.log N ≤ Real.log (N+1) := Real.log_le_log (by positivity) (by linarith)
    have hh' := div_le_div_of_nonneg_right (hNlog.trans h3) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    apply le_trans _ (mul_le_mul_of_nonneg_right p₃ ht0.le)
    simp only [div_eq_mul_inv] at hh hh' ⊢
    nlinarith only [hh,hh',ht]

end CommonPrime.PrimeSum
