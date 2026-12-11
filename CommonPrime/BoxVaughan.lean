module

public import CommonPrime.BoxSpacing
public import CommonPrime.VaughanRows

@[expose] public section
noncomputable section
namespace CommonPrime.PrimeSum
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction

/-- Turn separation in the actual field into a geometric bound for a
specified range of harmonics. R simultaneously bounds the Fourier height. -/
private theorem short_harmonics {s : Finset ℕ} (hs : ∀ c ∈ s, 1 < c ∧ Squarefree c)
    {v : s → ℤ} (hv : ∃ c, v c ≠ 0) (j : ℤ) {R : ℕ} (hR : 10 ≤ R)
    (hV : radicalHeight v ≤ R) {k m : ℕ} (hm : 0 < m) (hmk : m ≤ R^k) (l r : ℕ) :
    ‖∑ i ∈ Ico l r, osc (i*(m*(radicalFrequency v+j/4)))‖ ≤
      (R:ℝ)^((k+3)*Module.finrank ℚ (radicalField s)) := by
  let D := Module.finrank ℚ (radicalField s)
  have Dpos : 0 < D := Module.finrank_pos
  have R10 : (10:ℝ) ≤ R := by exact_mod_cast hR
  have R1 : (1:ℝ) ≤ R := by linarith
  have R0 : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have height0 := radicalHeight_nonneg v
  have hmk' : (m:ℝ) ≤ (R:ℝ)^k := by exact_mod_cast hmk
  have rk := one_le_pow₀ (n := k) R1
  have hp : 2+8*(m:ℝ)*radicalHeight v ≤ (R:ℝ)^(k+2) := by
    calc
      _ ≤ 2+8*(R:ℝ)^k*R := by gcongr
      _ ≤ ((R:ℝ)^k*R)*R := by
        nlinarith only [mul_le_mul_of_nonneg_left R10 (mul_nonneg (pow_nonneg R0 k) R0),
          mul_le_mul rk R1 (by norm_num : (0:ℝ) ≤ 1) (pow_nonneg R0 k)]
      _ = _ := by ring
  apply (box_harmonic_bound s hs v hv j m hm l r).trans
  change 2*_^(D-1) ≤ _
  calc
    _ ≤ (R:ℝ)*((R:ℝ)^(k+2))^(D-1) := by
      gcongr; linarith
    _ = (R:ℝ)^((k+2)*(D-1)+1) := by rw [pow_succ' (R:ℝ) ((k+2)*(D-1)),pow_mul]
    _ ≤ _ := pow_le_pow_right₀ R1 (by
      change (k+2)*(D-1)+1 ≤ (k+3)*D
      have := Nat.mul_le_mul_left (k+2) (Nat.sub_le D 1)
      nlinarith)

private theorem signed_difference {θ D : ℝ} {d m n : ℕ} (hmn : m ≠ n)
    (hm : m < n+d) (hn : n < m+d) (l r : ℕ)
    (h : ∀ k : ℕ, 0 < k → k ≤ d → ‖∑ i ∈ Ico l r, osc (i*(k*θ))‖ ≤ D) :
    ‖∑ i ∈ Ico l r, osc (i*(((m:ℝ)-n)*θ))‖ ≤ D := by
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have eq (i : ℕ) : osc (i*(((m:ℝ)-n)*θ)) = star (osc (i*(((n:ℝ)-m)*θ))) := by
      rw [← osc_neg]; congr 1; ring
    simp_rw [eq]
    rw [← star_sum,norm_star,← Nat.cast_sub hlt.le]
    exact h (n-m) (by omega) (by omega)
  · rw [← Nat.cast_sub hgt.le]
    exact h (m-n) (by omega) (by omega)

/-- A finite Vaughan estimate for every mode, every shift and every prefix
endpoint. Its row factor uses the average square of the divisor count.
The cutoff sizes are chosen relative to the actual degree D. -/
theorem box_mangoldt_bound (s : Finset ℕ) (hs : ∀ c ∈ s, 1 < c ∧ Squarefree c)
    (v : s → ℤ) (hv : ∃ c, v c ≠ 0) (j : ℤ) (R Z N : ℕ)
    (hR : 10 ≤ R) (hV : radicalHeight v ≤ R) (hN : 0 < N) (hnZ : N ≤ 2*Z)
    (hL : 1+Real.log (2*(N:ℝ)) ≤ R) (hG : (Nat.log 2 N:ℝ)+1 ≤ R)
    (hZ : (R:ℝ)^(6100*(Module.finrank ℚ (radicalField s))^2) ≤ Z) :
    ‖expPrefix N Λ (radicalFrequency v+j/4)‖ ≤ 14*(Z:ℝ)/(R:ℝ)^10 := by
  let D := Module.finrank ℚ (radicalField s)
  let d := R^100
  let U := R^(512*D)
  let K := (R:ℝ)^((1024*D+3)*D)
  let Q := (R:ℝ)^(103*D)
  let A := 2*(1+Real.log (2*(N:ℝ)))^2
  let L := Real.log ((N:ℝ)+1)
  have Dpos : 0 < D := Module.finrank_pos
  have R10 : (10:ℝ) ≤ R := by exact_mod_cast hR
  have R1 : (1:ℝ) ≤ R := by linarith
  have R0 : (0:ℝ) < R := by linarith
  have hU : 0 < U := Nat.pow_pos (by omega : 0 < R)
  have hd : 0 < d := Nat.pow_pos (by omega : 0 < R)
  have hdU : d ≤ U := Nat.pow_le_pow_right (by omega) (by omega)
  have A0 : 0 ≤ A := by dsimp [A]; positivity
  have L0 : 0 ≤ L := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have KL : 0 ≤ K := pow_nonneg R0.le _
  have Q0 : 0 ≤ Q := pow_nonneg R0.le _
  have L1 : L ≤ R := by
    have := Real.log_le_log (by positivity : 0 < (N:ℝ)+1)
      (by
        have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
        linarith : (N:ℝ)+1 ≤ 2*N)
    dsimp [L]; linarith
  have AL : A ≤ 2*(R:ℝ)^2 := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ _ hL
    have := Real.log_nonneg (show (1:ℝ) ≤ 2*N by exact_mod_cast (show 1 ≤ 2*N by omega))
    linarith
  have estimate := vaughan_range_estimate (θ := radicalFrequency v+j/4) hN hU hd hdU KL A0 Q0
    (fun m hm hmt l r ↦ ?_) (fun M hm hn ↦ typeII_row_energy U M N hm hn)
    (fun m n hmn hm hn l r ↦ signed_difference hmn hm hn l r (fun k hk hkd ↦
      short_harmonics hs hv j hR hV hk hkd l r))
  · change ‖_‖ ≤ U*L+2*L*K*(U:ℝ)^4+L*K*((U:ℝ)^2)^4+
      ((Nat.log 2 N:ℝ)+1)*(2*N*A*L*Real.sqrt (1/(d:ℝ)+2*Q/U)) at estimate
    have Ucast : (U:ℝ) = (R:ℝ)^(512*D) := by simp [U]
    have dcast : (d:ℝ) = (R:ℝ)^100 := by simp [d]
    have Usave : 2*Q/U ≤ 2/(R:ℝ)^100 := by
      rw [Ucast,div_le_div_iff₀ (by positivity) (by positivity)]
      dsimp [Q]; rw [mul_assoc,← pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ R1 (by omega)) (by norm_num)
    have root : Real.sqrt (1/(d:ℝ)+2*Q/U) ≤ 2/(R:ℝ)^50 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity),dcast,div_pow,← pow_mul]
      norm_num only [Nat.reduceMul]
      calc
        _ ≤ 1 / (R:ℝ)^100 + 2 / (R:ℝ)^100 := add_le_add_right Usave _
        _ ≤ _ := by rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    have spare (e : ℕ) (he : e+10 ≤ 6100*D^2) : (R:ℝ)^e ≤ (Z:ℝ)/(R:ℝ)^10 := by
      rw [le_div_iff₀ (by positivity),← pow_add]
      exact (pow_le_pow_right₀ R1 he).trans hZ
    have a1 : (U:ℝ)*L ≤ (Z:ℝ)/(R:ℝ)^10 := by
      rw [Ucast]
      calc _ ≤ (R:ℝ)^(512*D)*R := by gcongr
           _ = (R:ℝ)^(512*D+1) := (pow_succ ..).symm
           _ ≤ _ := spare _ (by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) D])
    have typeI (k : ℕ) (hk : k ≤ 8) : L*K*(U:ℝ)^k ≤ (Z:ℝ)/(R:ℝ)^10 := by
      rw [Ucast]; dsimp [K]
      calc
        _ ≤ ((R:ℝ)*(R:ℝ)^((1024*D+3)*D))*((R:ℝ)^(512*D))^k := by gcongr
        _ = (R:ℝ)^(((1024*D+3)*D+1)+(512*D)*k) := by rw [pow_add,pow_succ',← pow_mul (R:ℝ) (512*D) k]
        _ ≤ _ := spare _ (by nlinarith [Nat.mul_le_mul_left (512*D) hk,Nat.le_self_pow (by decide : 2 ≠ 0) D])
    have a2 : 2*L*K*(U:ℝ)^4 ≤ 2*((Z:ℝ)/(R:ℝ)^10) := by
      linarith only [typeI 4 (by decide)]
    have a3 := typeI 8 (by decide)
    have a4' : ((Nat.log 2 N:ℝ)+1)*(2*N*A*L*Real.sqrt (1/(d:ℝ)+2*Q/U)) ≤ 8*Z/(R:ℝ)^10 := by
      calc
        _ ≤ (R:ℝ)*(2*(2*(Z:ℝ))*(2*(R:ℝ)^2)*R*(2/(R:ℝ)^50)) := by
          gcongr; exact_mod_cast hnZ
        _ = 16*Z/(R:ℝ)^46 := by field_simp; ring
        _ ≤ _ := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hp : 2*(R:ℝ)^10 ≤ (R:ℝ)^46 := by
            calc _ ≤ (R:ℝ)*(R:ℝ)^10 := by gcongr; linarith
                 _ = (R:ℝ)^11 := (pow_succ' ..).symm
                 _ ≤ _ := pow_le_pow_right₀ R1 (by decide)
          nlinarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) Z)]
    apply estimate.trans
    rw [← pow_mul]; norm_num only [Nat.reduceMul]
    have h8 : 8*(Z:ℝ)/(R:ℝ)^10 = 8*((Z:ℝ)/R^10) := by ring
    rw [h8] at a4'
    calc
      _ ≤ Z/(R:ℝ)^10 + 2*((Z:ℝ)/R^10) + Z/(R:ℝ)^10 + 8*((Z:ℝ)/R^10) :=
        add_le_add (add_le_add (add_le_add a1 a2) a3) a4'
      _ ≤ _ := by
        rw [mul_div_assoc]; linarith only [div_nonneg (Nat.cast_nonneg (α := ℝ) Z) (pow_nonneg R0.le 10)]
  · have hu2 : U*U = R^(1024*D) := by
      dsimp [U]; rw [← pow_add]; congr 1; omega
    have hh := short_harmonics hs hv j hR hV hm (hu2 ▸ hmt) l r
    apply hh.trans
    apply le_mul_of_one_le_right KL
    exact one_le_pow₀ (by exact_mod_cast hm)

end CommonPrime.PrimeSum
