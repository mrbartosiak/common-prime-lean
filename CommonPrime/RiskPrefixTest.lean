module

public import CommonPrime.PrefixMoments

@[expose] public section
noncomputable section
namespace CommonPrime
open Real MeasureTheory Finset Filter
open scoped Topology

private def Wv (m : ℕ) : C(Phases,ℝ) := ⟨centeredWave m,by
  unfold centeredWave; split_ifs; exact (wave_continuous _).comp (continuous_apply _); exact continuous_const⟩

private theorem rad_gt {m : ℕ} (hm : ¬IsSquare m) : 1 < radical m := by
  have := (parts_spec m).2.1.ne_zero
  have := mt (parts_spec m).2.2.mp hm; omega

private theorem harm_pos {m : ℕ} (hm : ¬IsSquare m) : 0 < harmonic m := by
  by_contra! h
  have hh := (parts_spec m).1
  simp [Nat.eq_zero_of_le_zero h] at hh
  exact hm (hh ▸ ⟨0,rfl⟩)

private theorem Wv_sample {m : ℕ} (hm : ¬IsSquare m) (p : ℕ) :
    Wv m (primePhases p) = sampledCos (Real.sqrt m) (-(3*Real.pi/4)) p := by
  change centeredWave m (primePhases p) = _
  rw [centeredWave,dite_eq_left (rad_gt hm),primePhases,wave_coe]
  have hs : (harmonic m:ℝ)^2*radical m = m := by exact_mod_cast (parts_spec m).1
  have he : Real.sqrt m = harmonic m*Real.sqrt (radical m) := by
    rw [← hs,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
  dsimp only [label,sampledCos]; rw [he]; congr 1; ring

private theorem Wv_pair {m n : ℕ} (hm : ¬IsSquare m) (hn : ¬IsSquare n) :
    ∫ u, Wv m u*Wv n u ∂phaseLaw = if m=n then 1/2 else 0 := by
  change (∫ u, centeredWave m u*centeredWave n u ∂phaseLaw) = _
  simp only [centeredWave,rad_gt hm,rad_gt hn,↓reduceDIte,shared_wave_pair _ _ (harm_pos hm) (harm_pos hn)]
  by_cases h : m=n
  · subst n; simp
  · have hh : ¬(label m (rad_gt hm)=label n (rad_gt hn) ∧ harmonic m=harmonic n) := by
      rintro ⟨he,hk⟩
      have hr : radical m = radical n := congrArg Subtype.val he
      exact h (by rw [← (parts_spec m).1,hr,hk,(parts_spec n).1])
    simp [h,hh]

private theorem Wv_mean {m : ℕ} (hm : ¬IsSquare m) : ∫ u, Wv m u ∂phaseLaw = 0 := by
  change (∫ u, centeredWave m u ∂phaseLaw) = _
  simp only [centeredWave,rad_gt hm,↓reduceDIte]
  have he := Measure.infinitePi_map_eval (fun _ : Label ↦ haar₁) (label m (rad_gt hm))
  have hh := integral_map (μ := phaseLaw) (measurable_pi_apply (label m (rad_gt hm))).aemeasurable (f := wave (harmonic m))
    (wave_continuous _).aestronglyMeasurable
  change Measure.map _ phaseLaw = _ at he
  rw [he] at hh; exact hh.symm.trans (wave_mean (harm_pos hm))

private def tests : Submodule ℝ C(Phases,ℝ) where
  carrier := {f | Tendsto (fun T ↦ primeAverage T (fun p ↦ f (primePhases p))) atTop (𝓝 (∫ u, f u ∂phaseLaw))}
  zero_mem' := by simp [primeAverage]
  add_mem' := by
    intro f g hf hg
    change Tendsto _ _ _
    simp only [ContinuousMap.add_apply,primeAverage_add,integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    exact hf.add hg
  smul_mem' := by
    intro c f hf; change Tendsto _ _ _
    simp only [ContinuousMap.smul_apply,smul_eq_mul,primeAverage_mul,integral_const_mul]
    exact hf.const_mul c

private def atoms : Set C(Phases,ℝ) := {f | f=1 ∨ ∃ m : ℕ, ¬IsSquare m ∧ f=Wv m}

private theorem wave_tests {m : ℕ} (hm : ¬IsSquare m) : Wv m ∈ tests := by
  change Tendsto _ _ _
  simp_rw [Wv_sample hm]; rw [Wv_mean hm]
  simpa using sampledCos_limit (n := 0) hm (Real.sqrt m) (-(3*Real.pi/4)) (Or.inl (by simp))

private theorem atom_product (f g : C(Phases,ℝ)) (hf : f ∈ atoms) (hg : g ∈ atoms) : f*g ∈ tests := by
  rcases hf with rfl | ⟨m,hm,rfl⟩ <;> rcases hg with rfl | ⟨n,hn,rfl⟩
  · rw [one_mul]; change Tendsto _ _ _; simpa using primeAverage_one
  · rw [one_mul]; exact wave_tests hn
  · rw [mul_one]; exact wave_tests hm
  · change Tendsto (fun T ↦ primeAverage T (fun p ↦ Wv m (primePhases p)*Wv n (primePhases p))) _ (𝓝 (∫ u, Wv m u*Wv n u ∂phaseLaw))
    simp_rw [Wv_sample hm,Wv_sample hn,Wv_pair hm hn]
    exact sampledCos_pair_limit hm _

private theorem span_product {f g : C(Phases,ℝ)} (hf : f ∈ Submodule.span ℝ atoms)
    (hg : g ∈ Submodule.span ℝ atoms) : f*g ∈ tests := by
  let paired (f : C(Phases,ℝ)) := tests.comap (LinearMap.mulLeft ℝ f)
  have gen {a : C(Phases,ℝ)} (ha : a ∈ atoms) : Submodule.span ℝ atoms ≤ paired a :=
    Submodule.span_le.mpr (fun x hx ↦ atom_product a x ha hx)
  have hh : Submodule.span ℝ atoms ≤ paired g := by
    apply Submodule.span_le.mpr; intro a ha
    change g*a ∈ tests; rw [mul_comm]; exact gen ha hg
  rw [mul_comm]; exact hh hf

/-- The finite-prefix quadratic test for every real coefficient c on the
actual residue-three primes. This is precisely the test consumed by the
fixed-risk transfer, including its constant and cross terms. -/
theorem disk_prefix_test (c : ℝ) : PrefixTest c := by
  intro H
  let S := Submodule.span ℝ atoms
  have h₁ : (1:C(Phases,ℝ)) ∈ S := Submodule.subset_span (Or.inl rfl : (1:C(Phases,ℝ)) ∈ atoms)
  have hw (m : ℕ) : Wv m ∈ S := by
    by_cases hm : IsSquare m
    · have hzero : Wv m=0 := by
        ext u; change centeredWave m u=0
        simp [centeredWave,(parts_spec _).2.2.mpr hm]
      rw [hzero]; exact S.zero_mem
    · exact Submodule.subset_span (Or.inr ⟨m,hm,rfl⟩ : Wv m ∈ atoms)
  let affinePart (a : ℕ) : C(Phases,ℝ) :=
    meanPrefix a H • 1+∑ i ∈ range H, weight (i+1) • Wv (a*(i+1)) - mean a • 1
  have hpre (a : ℕ) : affinePart a ∈ S := S.sub_mem (S.add_mem (S.smul_mem _ h₁)
    (S.sum_mem fun i _ ↦ S.smul_mem _ (hw _))) (S.smul_mem _ h₁)
  let f := affinePart 1 - c • affinePart 2
  have hf : f ∈ S := S.sub_mem (hpre 1) (S.smul_mem _ (hpre 2))
  have he (u : Phases) : f u = affinePrefix c H u := by
    simp [f,affinePart,affinePrefix,fullValue,centeredPrefix,term,Wv,smul_eq_mul]
  have h := span_product hf hf
  change Tendsto (fun T ↦ primeAverage T (fun p ↦ f (primePhases p)*f (primePhases p))) _ (𝓝 (∫ u, f u*f u ∂phaseLaw)) at h
  simpa only [he,sq] using h

end CommonPrime
