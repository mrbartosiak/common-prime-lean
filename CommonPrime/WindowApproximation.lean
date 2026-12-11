module

public import CommonPrime.SpectralApproximation
public import CommonPrime.DiskSmoothing
public import CommonPrime.DiskWindow

@[expose] public section
noncomputable section
namespace CommonPrime
open Real Filter Finset PrimeSum
open scoped Topology

/-- Uniform approximation to the actual closed counts on the dyadic interval,
using the explicitly tapered moving prefix. The taper is fixed across all
primes in the interval. -/
theorem tapered_disk_approximation (a : ℕ) (ha : 0<a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Z : ℕ in atTop, ∀ p : ℕ, Z < p → p ≤ 2*Z →
      |diskError a p-taperFull (radialFejer (diskWindow Z)) a (movingCutoff p^2) p| ≤ C/base Z := by
  obtain ⟨A,hA,hphys⟩ := smoothDisk_error (by norm_num : (0:ℝ)<1/100)
  obtain ⟨S,hS,hspec⟩ := smooth_spectral_error
  obtain ⟨H,hH,hharm⟩ := shell_reciprocal_sum (by norm_num : (0:ℝ)<1/100)
  obtain ⟨P,hP,hpars⟩ := diskWindow_bounds a ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp hphys
  refine ⟨A*(1+32*P)+S*H*P,by positivity,?_⟩
  filter_upwards [hpars,eventually_ge_atTop N,base_atTop.eventually_ge_atTop 2] with Z hZ hn ht
  intro p hl hu
  let L := diskWindow Z
  let Q := movingCutoff p^2
  let X := a*p^2
  let R := (p:ℝ)*Real.sqrt a
  let t := base Z
  let F := taperFull (radialFejer L) a Q p
  have t1 : 1≤t := by change 2≤t at ht; linarith
  have t0 : 0<t := by linarith
  have pp : 0<p := by omega
  have hr : 0<R := mul_pos (Nat.cast_pos.mpr pp) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr ha))
  have par := hZ p hl hu
  have lp : (0:ℝ)<L := by exact_mod_cast (show 0<L from lt_of_lt_of_le (by decide : 0<2) par.degree)
  have nx : N ≤ X := by
    have hh := Nat.mul_le_mul_right (p^2) ha
    dsimp [X]; exact ((hn.trans hl.le).trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) p)).trans (by simpa using hh)
  have phys := hN X nx L par.degree
  rw [diskRadius] at phys
  change _ ≤ A*(X:ℝ)^(1/100:ℝ)*(1+R*(4*(1+Real.log L)/L)) at phys
  have spec := hspec a p L Q ha pp (by exact_mod_cast lp) par.support
  change |smoothDiskCount X L-Real.pi*R^2-Real.sqrt R*F| ≤ _ at spec
  have hlog : 0≤1+Real.log Q := by
    have qs : 1 ≤ Q := by have := par.support; have := par.degree; dsimp [Q,L] at *; nlinarith
    linarith [Real.log_nonneg (by exact_mod_cast qs : (1:ℝ)≤Q)]
  have fac : R*(4*(1+Real.log L)/L) ≤ 32*P*t^2502 := by
    rw [← mul_div_assoc,div_le_iff₀ lp]
    calc
      _ ≤ t^10001*(4*(P*t)) := by gcongr; exacts [par.radius_upper,par.degree_log]
      _ = 4*P*t^2502*t^7500 := by ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left par.degree_lower (by positivity : 0 ≤ 4*P*t^2502)]
  have pb : |(smoothDiskCount X L)-(closedCount X:ℝ)| ≤ A*(1+32*P)*t^2802 := by
    apply phys.trans
    calc
      _ ≤ A*t^300*((1+32*P)*t^2502) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left par.disk_subpower hA
        · nlinarith only [fac,one_le_pow₀ t1 (n := 2502)]
        · have hh : 0 ≤ 1+Real.log L := by linarith [Real.log_nonneg (by exact_mod_cast (show 1≤L from (by omega : 1≤2).trans par.degree) : (1:ℝ)≤L)]
          positivity
        · positivity
      _ = _ := by ring
  have sb : |smoothDiskCount X L-Real.pi*R^2-Real.sqrt R*F| ≤ S*H*P*t^301 := by
    apply spec.trans ((mul_le_mul_of_nonneg_left (hharm Q) hS).trans _)
    calc
      _ ≤ S*(H*t^300*(P*t)) := by
        apply mul_le_mul_of_nonneg_left _ hS
        exact mul_le_mul (mul_le_mul_of_nonneg_left par.shell_subpower hH) par.shell_log hlog (by positivity)
      _ = _ := by ring
  have hra : R^2=((X:ℕ):ℝ) := by dsimp only [R]; rw [← diskRadius a p]; exact Real.sq_sqrt (Nat.cast_nonneg _)
  have form : diskError a p-F=((closedCount X:ℝ)-Real.pi*R^2-Real.sqrt R*F)/Real.sqrt R := by
    unfold diskError; rw [hra]; dsimp [X,R]; push_cast; field_simp
  rw [form,abs_div,abs_of_pos (Real.sqrt_pos.mpr hr),div_le_div_iff₀ (Real.sqrt_pos.mpr hr) t0]
  have tri := abs_add_le ((closedCount X:ℝ)-smoothDiskCount X L)
    (smoothDiskCount X L-Real.pi*R^2-Real.sqrt R*F)
  rw [abs_sub_comm (closedCount X:ℝ)] at tri
  have bd : |(closedCount X:ℝ)-Real.pi*R^2-Real.sqrt R*F| ≤ A*(1+32*P)*t^2802+S*H*P*t^301 := by
    convert tri.trans (add_le_add pb sb) using 2; ring
  apply (mul_le_mul_of_nonneg_right bd t0.le).trans
  calc
    _ = A*(1+32*P)*t^2803+S*H*P*t^302 := by ring
    _ ≤ A*(1+32*P)*t^5000+S*H*P*t^5000 := by gcongr <;> decide
    _ = (A*(1+32*P)+S*H*P)*t^5000 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left par.normalizer_lower (by positivity)

end CommonPrime
