module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Energy
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Basic
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Lift.Keep
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Insertion

/-! Paying a bounded factor to retain a power of one radius, disorder/average.md
section on conditioning at fixed field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average

open MeasureTheory PhaseDiagram
open LeeYang (mean prior)
open FixedCenter.Large.Plane
open FixedCenter.Large.Lift (ramp continuous_ramp ramp_nonneg ramp_mono ramp_le_one ramp_eq_zero
  integral_weight_ge)
open LayerBridge.Capacity (mean_mono mean_const_mul)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ} {G : (V → Spin N) → ℝ}

/-- A monotone reading can be restricted to a radius at least one half.
The constant depends only on the dimension and on the local interaction bound. -/
theorem keep_radius (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : V)
    {p : ℝ} (hp : p ≤ ∫ s, ramp (radius A.i A.j s) ∂sphereLaw N)
    (hc : Continuous G) (hn : ∀ σ, 0 ≤ G σ)
    (hm : ∀ σ τ : V → Spin N, (∀ y, radius A.i A.j (σ y) ≤ radius A.i A.j (τ y)) →
      G σ ≤ G τ) :
    p / Real.exp (2 * |6 * D| + 4) * mean (A.action f) G ≤
      mean (A.action f) (fun σ => ramp (radius A.i A.j (σ x)) * G σ) := by
  let C := 2 * |6 * D| + 4
  let F := fun s : Spin N => ramp (radius A.i A.j s)
  let W := fun σ => Real.exp (A.action f σ)
  have hF : Continuous F := continuous_ramp.comp (continuous_radius A.i A.j)
  have hW : Continuous W := (Probe.continuous_action A f).rexp
  have hs (σ : V → Spin N) : p / Real.exp C *
      ∫ s, G (Function.update σ x s) * W (Function.update σ x s) ∂sphereLaw N ≤
        ∫ s, F s * (G (Function.update σ x s) * W (Function.update σ x s)) ∂sphereLaw N := by
    have hu : Continuous fun s : Spin N => Function.update σ x s := continuous_const.update x continuous_id
    have he := integral_weight_ge (sphereLaw N) hF (hc.comp hu) (hW.comp hu)
      (fun _ => ramp_nonneg _) (fun _ => hn _) (fun _ => (Real.exp_pos _).le) (Real.exp_pos C)
      (fun s t => ?_) (fun s t => ?_)
    · refine le_trans ?_ he
      refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp (Real.exp_pos _).le) ?_
      exact integral_nonneg fun _ => mul_nonneg (hn _) (Real.exp_pos _).le
    · change Real.exp _ ≤ Real.exp C * Real.exp _
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (action_change A hf x _ _ fun y hy => by
        simp only [Function.update_of_ne hy])
    · have h {s t : Spin N} (hst : radius A.i A.j s ≤ radius A.i A.j t) :
          G (Function.update σ x s) ≤ G (Function.update σ x t) := by
        refine hm _ _ fun y => ?_
        by_cases hy : y = x
        · simpa [hy] using hst
        · rw [Function.update_of_ne hy, Function.update_of_ne hy]
      rcases le_total (radius A.i A.j s) (radius A.i A.j t) with hst | hst
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (ramp_mono hst))
          (sub_nonpos.mpr (h hst))
      · exact mul_nonneg (sub_nonneg.mpr (ramp_mono hst)) (sub_nonneg.mpr (h hst))
  have hGW : Continuous fun σ => G σ * W σ := hc.mul hW
  have hFG : Continuous fun σ : V → Spin N => F (σ x) * (G σ * W σ) :=
    (hF.comp (continuous_apply x)).mul hGW
  have hu : Continuous fun q : (V → Spin N) × Spin N => Function.update q.1 x q.2 :=
    continuous_fst.update x continuous_snd
  have hi (R : (V → Spin N) → ℝ) (hR : Continuous R) :
      Integrable (fun σ => ∫ s, R (Function.update σ x s) ∂sphereLaw N) (spinProduct N V) := by
    have h : Continuous fun σ => ∫ s, R (Function.update σ x s) ∂sphereLaw N := by
      simpa only [Measure.restrict_univ] using
        continuous_parametric_integral_of_continuous (μ := sphereLaw N)
          (f := fun σ s => R (Function.update σ x s)) (hR.comp hu) isCompact_univ
    exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [mean, mean, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (LeeYang.partition_pos (Probe.continuous_action A f)).le
  change p / Real.exp C * ∫ σ, G σ * W σ ∂spinProduct N V ≤
    ∫ σ, F (σ x) * G σ * W σ ∂spinProduct N V
  simp only [mul_assoc (F _), Threshold.spin_insert x hGW, Threshold.spin_insert x hFG,
    Function.update_self]
  rw [← integral_const_mul]
  refine integral_mono ((hi _ hGW).const_mul _) ?_ hs
  simpa only [Function.update_self] using hi _ hFG

theorem keep_power (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (x : V)
    {p : ℝ} (hp : p ≤ ∫ s, ramp (radius A.i A.j s) ∂sphereLaw N)
    (hc : Continuous G) (hn : ∀ σ, 0 ≤ G σ)
    (hm : ∀ σ τ : V → Spin N, (∀ y, radius A.i A.j (σ y) ≤ radius A.i A.j (τ y)) →
      G σ ≤ G τ) (k : ℕ) :
    p / Real.exp (2 * |6 * D| + 4) * mean (A.action f) G ≤
      2 ^ k * mean (A.action f) (fun σ => radius A.i A.j (σ x) ^ k * G σ) := by
  refine (keep_radius A hf x hp hc hn hm).trans ?_
  rw [← mean_const_mul]
  have hr := (continuous_radius A.i A.j).comp (continuous_apply (A := fun _ : V => Spin N) x)
  refine mean_mono (Probe.continuous_action A _) ((continuous_ramp.comp hr).mul hc)
    (continuous_const.mul ((hr.pow k).mul hc)) fun σ => ?_
  rw [← mul_assoc, ← mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (hn σ)
  rcases le_total (radius A.i A.j (σ x)) (1/2) with h | h
  · rw [ramp_eq_zero h]
    exact pow_nonneg (mul_nonneg zero_le_two (radius_nonneg _)) _
  · exact (ramp_le_one _).trans (one_le_pow₀ (by linarith only [h]))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Average
end
