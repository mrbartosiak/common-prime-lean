module

public import CommonPrime.SplitPrime
public import CommonPrime.Numerical
public import Mathlib.NumberTheory.EulerProduct.Basic

@[expose] public section
noncomputable section
namespace CommonPrime.Euler
open Finset MeasureTheory
open scoped Real

def coeff (n : ℕ) := n.factorization.prod localCount
def t (n : ℕ) := (n:ℝ)^(-(3/2:ℝ))
def chi (n : ℕ) : ℝ := (ZMod.χ₄ (n:ZMod 4) : ℤ)
def energyTerm (n : ℕ) : ℝ := (coeff n:ℝ)^2*t n

theorem coeff_mul {m n : ℕ} (h : m.Coprime n) : coeff (m*n) = coeff m * coeff n := by
  have hd : Disjoint m.factorization.support n.factorization.support := h.disjoint_primeFactors
  unfold coeff; rw [Nat.factorization_mul_of_coprime h,Finsupp.prod_add_index_of_disjoint hd]

theorem coeff_power {p : ℕ} (hp : p.Prime) (k : ℕ) : coeff (p^k) = localCount p k := by
  simp [coeff,hp.factorization_pow,Finsupp.prod_single_index (localCount_zero p)]

theorem t_mul (m n : ℕ) : t (m*n) = t m*t n := by
  simp [t,Real.mul_rpow (by positivity : 0 ≤ (m:ℝ)) (by positivity : 0 ≤ (n:ℝ))]

theorem t_pow (p k : ℕ) : t (p^k) = (t p)^k := by
  induction k with
  | zero => simp [t]
  | succ k ih => rw [pow_succ,t_mul,ih,pow_succ]

theorem t_geometric {p : ℕ} (hp : p.Prime) : 0 < t p ∧ t p < 1 := by
  refine ⟨Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _,?_⟩
  apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)

theorem term_eq_weight (n : ℕ) : energyTerm n = (π^2/16)*weight n^2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · norm_num [energyTerm,t,weight,Real.zero_rpow]
  · unfold energyTerm weight
    rw [r₂_factorization n hn.ne']
    change (coeff n : ℝ)^2*t n = (π^2/16)*(((4*coeff n:ℕ):ℝ)*(n:ℝ)^(-(3/4:ℝ))/π)^2
    rw [div_pow,mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,show -(3/4:ℝ)*(2:ℕ) = -(3/2:ℝ) by norm_num]
    unfold t; field_simp [Real.pi_ne_zero]; ring

/-- Euler's product for the two disk energies before the local factors are simplified. -/
theorem disk_product (k : ℕ) (hk : k ≠ 0) :
    HasProd (fun p : Nat.Primes ↦ ∑' e : ℕ, (localCount p (e*k):ℝ)^2 * ((t p)^k)^e)
      ((π^2/16)*∑' n : ℕ, weight (n^k)^2) := by
  let f := fun n : ℕ ↦ energyTerm (n^k)
  have he (n : ℕ) : f n = (π^2/16)*weight (n^k)^2 := term_eq_weight _
  have hs : Summable (fun n ↦ ‖f n‖) := by
    have hh (n : ℕ) : ‖f n‖ = (π^2/16)*weight (n^k)^2 := by rw [he,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    simp_rw [hh]
    exact (weight_energy.comp_injective (fun m n h ↦ (Nat.pow_left_inj hk).mp h)).mul_left _
  have h1 : f 1 = 1 := by simp [f,energyTerm,coeff,t]
  have h0 : f 0 = 0 := by simp [f,energyTerm,t,hk,Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0)]
  have hm {m n : ℕ} (h : m.Coprime n) : f (m*n) = f m*f n := by
    simp only [f,energyTerm,mul_pow,coeff_mul ((h.pow_left k).pow_right k),Nat.cast_mul,t_mul]; ring
  have hh := EulerProduct.eulerProduct_hasProd h1 (@hm) hs h0
  simp_rw [he,tsum_mul_left] at hh
  convert hh using 1
  funext p
  rw [← tsum_mul_left]; apply tsum_congr; intro e
  rw [← term_eq_weight,energyTerm,← pow_mul p.val e k,coeff_power p.property,t_pow,← pow_mul, Nat.mul_comm k e]

theorem chi_mul (m n : ℕ) : chi (m*n) = chi m*chi n := by simp only [chi,Nat.cast_mul,map_mul,Int.cast_mul]
theorem chi_pow (p k : ℕ) : chi (p^k) = (chi p)^k := by simp only [chi,Nat.cast_pow,map_pow,Int.cast_pow]

private theorem chi_abs_le (n : ℕ) : |chi n| ≤ 1 := by
  unfold chi; rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> norm_num

private theorem t_summable : Summable t := Real.summable_nat_rpow.mpr (by norm_num)

theorem beta_series : ∑' n : ℕ, chi n*t n = betaValue := by
  let f := fun i : ℕ ↦ 2*i+1
  have hi : Function.Injective f := fun _ _ h ↦ by dsimp [f] at h; omega
  rw [← hi.tsum_eq (f := fun n ↦ chi n*t n)]
  · apply tsum_congr; intro i
    have hc := ZMod.χ₄_eq_neg_one_pow (n := f i) (by dsimp [f]; omega)
    have hd : f i/2 = i := by dsimp [f]; omega
    simp only [chi,hc,hd,Int.cast_pow,Int.cast_neg,Int.cast_one]
    rfl
  · intro n hn
    by_contra h
    have he : n%2 = 0 := by
      by_contra! h'; exact h ⟨n/2,by dsimp [f]; omega⟩
    exact hn (by change (ZMod.χ₄ (n:ZMod 4):ℤ)*t n = (0:ℝ); rw [ZMod.χ₄_nat_eq_if_mod_four,ite_eq_left he]; simp)

theorem beta_product :
    HasProd (fun p : Nat.Primes ↦ (1-chi p*t p)⁻¹) betaValue := by
  let f := fun n : ℕ ↦ chi n*t n
  have hs : Summable (fun n ↦ ‖f n‖) := t_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by unfold t; positivity : 0 ≤ t n)]
                simpa using mul_le_mul_of_nonneg_right (chi_abs_le n) (by unfold t; positivity : 0 ≤ t n))
  have hh := EulerProduct.eulerProduct_hasProd (f := f) (by simp [f,chi,t])
    (fun {m n} _ ↦ by simp [f,chi_mul,t_mul]; ring) hs (by simp [f,t,Real.zero_rpow (by norm_num : -(3/2:ℝ) ≠ 0)])
  rw [← beta_series]
  convert hh using 1
  funext p
  simp only [f,chi_pow,t_pow,← mul_pow]
  apply (tsum_geometric_of_norm_lt_one _).symm
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (t_geometric p.property).1]
  exact ((mul_le_mul_of_nonneg_right (chi_abs_le p) (t_geometric p.property).1.le).trans_lt
    (by simpa using (t_geometric p.property).2))

theorem zeta_product (s : ℝ) (hs : 1 < s) :
    HasProd (fun p : Nat.Primes ↦ (1-(p.val:ℝ)^(-s))⁻¹) (zetaValue s) := by
  let f : ℕ →* ℝ := {
    toFun := fun n ↦ (n:ℝ)^(-s)
    map_one' := by simp
    map_mul' := fun m n ↦ by simp [Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  have hsum : Summable (fun n ↦ ‖f n‖) := by
    simp only [f,MonoidHom.coe_mk,OneHom.coe_mk,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact Real.summable_nat_rpow.mpr (by linarith)
  have h₀ : f 0 = 0 := by simp [f,Real.zero_rpow (by linarith : -s ≠ 0)]
  have hh := EulerProduct.eulerProduct_hasProd (f := f) f.map_one
    (fun {m n} _ ↦ f.map_mul m n) hsum h₀
  have htail := hsum.of_norm.tsum_eq_zero_add
  rw [h₀,zero_add] at htail
  change _ = zetaValue s at htail
  rw [← htail]
  convert hh using 1
  funext p; simp_rw [map_pow]
  exact (tsum_geometric_of_norm_lt_one (hsum.of_norm.norm_lt_one p.property.one_lt)).symm

end CommonPrime.Euler
