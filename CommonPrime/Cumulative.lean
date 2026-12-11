module

public import CommonPrime.PrimeRisk
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace CommonPrime
open Filter MeasureTheory
open scoped Topology Real

/-- Eventual upper-bound formulation of (cumtail), including an arbitrarily small
additive slack at fixed cutoff. -/
def CumulativeEstimate (a : ℕ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ, 4 ≤ H →
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
    primeAverage T (fun p ↦ (diskError a p-diskPrefix a H p)^2) ≤
      C*(H:ℝ)^(-(1/2:ℝ))*Real.log (2*H)^4+ε

theorem cumulative_implies_sharp {a : ℕ} (h : CumulativeEstimate a) : SharpTail a := by
  obtain ⟨C,hC,h⟩ := h
  have hh := (isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  have ht : Tendsto (fun H : ℕ ↦ 2*(H:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have he : Tendsto (fun H : ℕ ↦ C*(H:ℝ)^(-(1/2:ℝ))*Real.log (2*H)^4) atTop (𝓝 0) := by
    have hh' := (hh.comp ht).const_mul (C*(2:ℝ)^(1/2:ℝ))
    rw [mul_zero] at hh'
    apply hh'.congr' 
    filter_upwards [eventually_ge_atTop 1] with H hH
    change C*(2:ℝ)^(1/2:ℝ)*(Real.log (2*H)^(4:ℝ)/(2*(H:ℝ))^(1/2:ℝ)) = _
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg H)]
    norm_num only [Real.rpow_ofNat]; field_simp
  intro ε hε
  filter_upwards [he.eventually (Iio_mem_nhds (by positivity : 0 < ε^2/2)),eventually_ge_atTop 4] with H hH h₄
  filter_upwards [h H h₄ (ε^2/2) (by positivity)] with T hT
  rw [← sample_sq] at hT
  apply (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
  linarith

end CommonPrime
