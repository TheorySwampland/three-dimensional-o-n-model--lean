module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Approximation.Wave

/-!
# Weighted polynomial approximation of bounded continuous signals
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Approximation

variable {m : ℕ}

open StatisticalMechanics.FixedCenter.Large.Window (Wave)
open Filter

theorem large_radius {a ε : ℝ} (ha : 0 < a) (he : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, R ≤ t → 2 ≤ ε * Real.exp (a*t^2) := by
  have hp : Tendsto (fun t : ℝ => ε * Real.exp (a*t^2)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp
      ((tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop ha)).const_mul_atTop he
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (hp.eventually
    (eventually_ge_atTop 2)))
  exact ⟨R, (hR R le_rfl).1, fun t ht => (hR t ht).2⟩

theorem fit_continuous {f : Values m → ℝ} (hf : Continuous f)
    (hu : ∀ x, |f x| ≤ 1) : Fit f := by
  intro a ha ε he
  obtain ⟨R,hR,hR'⟩ := large_radius ha (show 0 < ε / 4 by positivity)
  let g (u : Values m) := f (fun i => R * u i)
  have hg : Continuous g := hf.comp (continuous_pi fun i => continuous_const.mul
    (continuous_apply i))
  obtain ⟨w,hw,hw'⟩ := Wave.exists_near hg (fun _ _ => hu _) (show 0 < ε / 4 by positivity)
  obtain ⟨p,hp⟩ := fit_wave w R a ha (ε/2) (by positivity)
  refine ⟨p, fun y => ?_⟩
  let u : Values m := fun i => y i / R
  have h1 : ε/4 ≤ ε/4 * Real.exp (a * ‖y‖ ^ 2) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_exp_iff.mpr (by positivity))
  have h2 : |f y - w.value u| ≤ ε/2 * Real.exp (a * ‖y‖ ^ 2) := by
    by_cases hy : ‖y‖ ≤ R
    · have hub (i : Fin m) : |u i| ≤ 1 := by
        unfold u
        rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, one_mul]
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm y i).trans hy
      have heq : g u = f y := congrArg f <| funext fun i =>
        mul_div_cancel₀ _ hR.ne'
      have hb := hw' u hub
      rw [heq, abs_sub_comm] at hb
      linarith only [hb,h1,he]
    · have hb := (abs_sub (f y) (w.value u)).trans (add_le_add (hu _) (hw _))
      linarith only [hb,h1,hR' ‖y‖ (le_of_not_ge hy)]
  have h3 := (abs_sub_le _ (w.value u) _).trans (add_le_add h2 (hp y))
  exact h3.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Approximation
end
