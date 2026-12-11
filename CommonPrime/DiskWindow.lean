module

public import CommonPrime.SmallSplit

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Finset Filter PrimeSum
open scoped Topology

/-- Degree of the two one-dimensional Fejér kernels on a dyadic sample. -/
def diskWindow (Z : ℕ) := movingCutoff Z / 4

structure DiskWindowBounds (a Z p : ℕ) (P : ℝ) : Prop where
  degree : 2 ≤ diskWindow Z
  support : 2*(diskWindow Z)^2 ≤ (movingCutoff p)^2
  degree_lower : base Z^7500 ≤ 8*(diskWindow Z:ℝ)
  radius_upper : (p:ℝ)*Real.sqrt a ≤ base Z^10001
  normalizer_lower : base Z^5000 ≤ Real.sqrt (p*Real.sqrt a)
  disk_subpower : ((a*p^2:ℕ):ℝ)^(1/100:ℝ) ≤ base Z^300
  shell_subpower : ((movingCutoff p^2:ℕ):ℝ)^(1/100:ℝ) ≤ base Z^300
  degree_log : 1+Real.log (diskWindow Z) ≤ P*base Z
  shell_log : 1+Real.log (movingCutoff p^2:ℕ) ≤ P*base Z

theorem diskWindow_bounds (a : ℕ) (ha : 0<a) : ∃ P : ℝ, 0 ≤ P ∧ ∀ᶠ Z : ℕ in atTop,
    ∀ p : ℕ, Z < p → p ≤ 2*Z → DiskWindowBounds a Z p P := by
  obtain ⟨P,hP,hpars⟩ := mangoldt_parameters
  refine ⟨1+3*P,by linarith,?_⟩
  filter_upwards [hpars,base_atTop.eventually_ge_atTop (max 2 (2*Real.sqrt a)),eventually_ge_atTop (max 4 (4*a))]
    with Z hpar hz hZ
  intro p hl hu
  let t := base Z
  let L := diskWindow Z
  let M := movingCutoff p
  let X := a*p^2
  have ht : 2 ≤ t := (le_max_left ..).trans hz
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0<t := by linarith
  have hZ4 : 4 ≤ Z := (le_max_left ..).trans hZ
  have zpos : (0:ℝ)<Z := by exact_mod_cast (show 0<Z by omega)
  have ppos : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have oneA : 1 ≤ Real.sqrt a := (Real.one_le_sqrt.mpr (by exact_mod_cast ha))
  have hlarge : 4*a ≤ Z := (le_max_right ..).trans hZ
  have pT : t^10000=(Z:ℝ) := base_pow Z
  have pM : t^7500=(Z:ℝ)^(3/4:ℝ) := by
    unfold t base
    rw [← Real.rpow_mul_natCast zpos.le]; norm_num
  have hk : 8 ≤ movingCutoff Z := Nat.le_floor (by
    rw [← pM]; exact (by norm_num : (8:ℝ) ≤ 2^3).trans ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ ht1 (by decide))))
  have hL : 2 ≤ L := (Nat.le_div_iff_mul_le (by decide : 0<4)).mpr hk
  have hquad : 4*L ≤ movingCutoff Z := Nat.mul_div_le _ _
  have hM : 2*L ≤ M := (by omega : 2*L ≤ movingCutoff Z).trans (movingCutoff_mono hl.le)
  have hcv (v : ℕ) (hv : 1 ≤ v) : movingCutoff v ≤ v := by
    apply Nat.floor_le_of_le
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hv : (1:ℝ)≤v) (by norm_num : (3/4:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have hQ : M^2 ≤ X := (Nat.pow_le_pow_left (hcv p (by omega)) 2).trans (by dsimp [X]; nlinarith only [Nat.mul_le_mul_right (p^2) ha])
  have hX : X ≤ Z^3 := by
    calc
      X ≤ a*(2*Z)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu 2)
      _ = (4*a)*Z^2 := by ring
      _ ≤ Z^3 := by simpa only [show Z^3=Z*Z^2 by ring] using Nat.mul_le_mul_right (Z^2) hlarge
  have powX : (X:ℝ)^(1/100:ℝ) ≤ t^300 := by
    calc
      _ ≤ ((Z:ℝ)^3)^(1/100:ℝ) := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hX) (by norm_num)
      _ = _ := by rw [← pT,← pow_mul,← Real.rpow_natCast_mul ht0.le]; norm_num
  have hdata := hpar Z (by omega) (by omega)
  have hlog : Real.log Z ≤ P*t := (Real.log_le_log zpos (by linarith : (Z:ℝ) ≤ Z+1)).trans hdata.2.2.2.2.1
  have hMM : 0<M := by omega
  have hn : (0:ℝ)<(M^2:ℕ) := by positivity
  have hlogQ := Real.log_le_log hn (by exact_mod_cast hQ.trans hX : ((M^2:ℕ):ℝ)≤(Z:ℝ)^3)
  rw [Real.log_pow] at hlogQ
  have lpos : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have hLZ : L ≤ Z := (by omega : L ≤ movingCutoff Z).trans (hcv Z (by omega))
  have hlogL := Real.log_le_log lpos (by exact_mod_cast hLZ : (L:ℝ)≤Z)
  constructor
  · exact hL
  · nlinarith only [Nat.pow_le_pow_left hM 2,sq_nonneg L]
  · have hh := Nat.lt_floor_add_one ((Z:ℝ)^(3/4:ℝ))
    change _ < (movingCutoff Z:ℝ)+1 at hh
    have hu' : movingCutoff Z ≤ 4*L+3 := by dsimp [L,diskWindow]; omega
    have hu'' : (movingCutoff Z:ℝ) ≤ 4*(L:ℝ)+3 := by exact_mod_cast hu'
    rw [pM]; change _ ≤ 8*(L:ℝ)
    apply hh.le.trans
    apply (add_le_add hu'' (le_refl 1)).trans
    exact_mod_cast (show 4*L+3+1 ≤ 8*L by omega)
  · have hh : 2*Real.sqrt a ≤ t := (le_max_right ..).trans hz
    have hu' : (p:ℝ)≤2*Z := by exact_mod_cast hu
    change _ ≤ t^10001
    rw [pow_succ,pT]
    nlinarith only [mul_le_mul_of_nonneg_right hu' (Real.sqrt_nonneg (a:ℝ)),mul_le_mul_of_nonneg_left hh zpos.le]
  · apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    change (t^5000)^2 ≤ _
    rw [← pow_mul]; norm_num only [show (5000:ℕ)*2=10000 by decide]; rw [pT]
    exact (by exact_mod_cast hl.le : (Z:ℝ)≤p).trans (le_mul_of_one_le_right ppos.le oneA)
  · exact powX
  · exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ : ((M^2:ℕ):ℝ)≤X) (by norm_num)).trans powX
  · change 1+Real.log L ≤ (1+3*P)*t
    nlinarith only [hlogL,hlog,ht1,mul_nonneg (by linarith : (0:ℝ)≤P) ht0.le]
  · change 1+Real.log (M^2:ℕ) ≤ (1+3*P)*t
    norm_num only [Nat.cast_ofNat] at hlogQ
    apply add_le_add le_rfl hlogQ |>.trans
    nlinarith only [hlog,ht1]

end CommonPrime
