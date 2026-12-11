module

public import CommonPrime.MarginalProduct
public import CommonPrime.SplitPrimeAbundance
public import CommonPrime.CharacteristicFaces
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Integral.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- Rapid enough decay on the positive half-line, from distinct split-prime
coordinates above the fixed scale. -/
theorem marginal_charFun_decay (a : ℕ) (ha : 0 < a) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ u : ℝ in atTop,
      ‖charFun (phaseLaw.map (W a)) u‖ ≤ Real.exp (-c*u^(1/2:ℝ)) := by
  obtain ⟨C,hC,hblock⟩ := prime_circleBlock_sup
  let B := (8/Real.pi)^2/2
  let V := B*(4:ℝ)^(-(3/2:ℝ))
  have Bpos : 0 < B := by dsimp [B]; positivity
  have Vpos : 0 < V := by dsimp [V]; positivity
  refine ⟨V/40,by positivity,?_⟩
  let Y (u : ℝ) := ⌈u^2⌉₊
  have hY : Tendsto Y atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hc : Tendsto (fun u : ℝ ↦ C*u^(-(7/16:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/16)).const_mul C
  filter_upwards [hY.eventually dyadicSplit_mass,hY.eventually_ge_atTop a,eventually_ge_atTop (1:ℝ),
    hc.eventually_le_const (by norm_num : (0:ℝ)<1)] with u hcard hya hu hsmall
  have up : 0<u := by linarith
  have hy : 0<Y u := by omega
  have Yp : (0:ℝ)<Y u := by exact_mod_cast hy
  have ylo : u^2 ≤ (Y u:ℝ) := Nat.le_ceil _
  have yhi : (Y u:ℝ) ≤ 2*u^2 := by
    have := Nat.ceil_lt_add_one (sq_nonneg u)
    change (Y u:ℝ) < u^2+1 at this
    nlinarith only [this,mul_le_mul hu hu (by norm_num : (0:ℝ) ≤ 1) up.le]
  let P := dyadicSplit (Y u)
  have hp (q : ℕ) (hq : q ∈ P) : q.Prime ∧ a < q :=
    ⟨(dyadicSplit_mem hq).2.2.1,hya.trans_lt (dyadicSplit_mem hq).1⟩
  have size (q : ℕ) (hq : q ∈ P) : u*(C*(q:ℝ)^(-(23/32:ℝ))) ≤ 1 := by
    have hq' := ylo.trans (Nat.cast_le.mpr (dyadicSplit_mem hq).1.le)
    have hqpow := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos up) hq' (by norm_num : -(23/32:ℝ) ≤ 0)
    calc
      _ ≤ C*(u*(u^2)^(-(23/32:ℝ))) := by linarith only [mul_le_mul_of_nonneg_left hqpow (mul_nonneg hC up.le)]
      _ = C*u^(-(7/16:ℝ)) := by
        rw [← Real.rpow_natCast_mul up.le]
        congr 1
        calc
          _ = u^(1:ℝ)*u^((2:ℝ)*(-(23/32:ℝ))) := by simp
          _ = _ := by rw [← Real.rpow_add up]; norm_num
      _ ≤ _ := hsmall
  have var (q : ℕ) (hq : q ∈ P) : V*u^(-3:ℝ) ≤ weight q^2/2 := by
    apply le_trans _ (split_weight_lower hy hq)
    have hb := Real.rpow_le_rpow_of_nonpos (by positivity : 0<2*(Y u:ℝ))
      (by linarith : 2*(Y u:ℝ) ≤ 4*u^2) (by norm_num : -(3/2:ℝ) ≤ 0)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (sq_nonneg u),← Real.rpow_natCast_mul up.le] at hb
    norm_num only [Nat.cast_ofNat,show (2:ℝ)* -(3/2:ℝ) = -3 by norm_num] at hb
    dsimp only [V]
    rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ Bpos.le
    norm_num at hb ⊢; exact hb
  have hcf := marginal_prime_contraction ha P hp u (V*u^(-3:ℝ)) (by
    intro q hq H t
    rw [abs_mul,abs_of_pos up]
    apply (mul_le_mul_of_nonneg_left (hblock a q H ha (hp q hq).1 (hp q hq).2 t) up.le).trans (size q hq)) var
  apply hcf.trans (Real.exp_le_exp.mpr ?_)
  have card : u^(3/2:ℝ) ≤ 10*(P.card:ℝ) := by
    have h := (Real.rpow_le_rpow (sq_nonneg u) ylo (by norm_num : (0:ℝ) ≤ 3/4)).trans hcard
    rw [← Real.rpow_natCast_mul up.le] at h
    norm_num at h ⊢; exact h
  have e : u^(3/2:ℝ)*u^2*u^(-3:ℝ) = u^(1/2:ℝ) := by
    rw [← Real.rpow_natCast u 2,← Real.rpow_add up,← Real.rpow_add up]
    norm_num
  have big := mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ u^2*(V*u^(-3:ℝ)))
  nlinarith only [big,congrArg (V*·) e]

theorem integrable_marginal_charFun (a : ℕ) (ha : 0 < a) :
    Integrable (charFun (phaseLaw.map (W a))) := by
  obtain ⟨c,hc,h⟩ := marginal_charFun_decay a ha
  apply (continuous_charFun (μ := phaseLaw.map (W a))).locallyIntegrable.integrable_of_isBigO_atTop_of_norm_isNegInvariant
    (g := fun u : ℝ ↦ Real.exp (-c*u^(1/2:ℝ)))
  · exact ae_of_all _ fun x ↦ by simp [Function.comp_def,charFun_neg]
  · apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [h] with u hu
    simpa only [one_mul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using hu
  · refine ⟨Ioi 0,Ioi_mem_atTop _,?_⟩
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num)
      (by norm_num : (0:ℝ)<1/2) hc

/-- Uniform in the location of each face and valid for closed strips. -/
theorem marginal_closed_face_bound (a : ℕ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y h : ℝ, 0<h → phaseLaw.real {ω | |W a ω-y| ≤ h} ≤ C*h := by
  have hm : Measurable (W a) := measurable_const.add (Lp.stronglyMeasurable _).measurable
  obtain ⟨C,hC,h⟩ := face_bound_of_integrable_charFun _ (integrable_marginal_charFun a ha)
  refine ⟨C,hC,fun y r hr ↦ ?_⟩
  have hh := h y r hr
  rw [map_measureReal_apply hm (by measurability)] at hh
  exact hh

end CommonPrime
