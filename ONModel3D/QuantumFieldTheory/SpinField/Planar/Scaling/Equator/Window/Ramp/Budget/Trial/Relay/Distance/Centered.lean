module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Rebase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Power
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.Ring

/-! A bound in the full-lattice reference gives the same order of
moment after centering in the actual local free volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}

theorem score_centered (i : Distance) (hν : ResamplesWindow β C ν)
    (hμ : ResamplesWindow β C μ) (hi : Invariant β μ C) (hu : Updates β D μ)
    (σ : SpinConfiguration 2) :
    i.score β μ D C σ ≤ 2 * (i.score β ν D C σ +
      ∫ τ, i.score β ν D C τ ∂μ.toMeasure) := by
  have h₁ : Continuous (signAverage β ν D C σ) := continuous_curry σ (joint_signAverage _ _ _ _)
  have h₂ := continuous_density β ν μ C
  have hl : Integrable (fun y => i.gap (signAverage β ν D C σ y) 1) (base ν C) :=
    (i.continuous_gap h₁ continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hr : Integrable (fun y => i.gap (density β ν μ C y) 1) (base ν C) :=
    (i.continuous_gap h₂ continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he := i.gap_average μ.toMeasure (base ν C) (joint_signAverage β ν D C)
    (fun _ _ => (signAverage_pos _ _ _ _ _ _).le)
  simp only [sign_mean hi hu] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl he) zero_le_two)
  rw [i.change_score hν hμ, score, ← integral_add hl hr, ← integral_const_mul]
  exact integral_mono ((i.continuous_gap h₁ h₂).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((hl.add hr).const_mul _)
    (fun y => i.gap_triangle (signAverage β ν D C σ y) (density β ν μ C y) 1)

theorem centered_power (i : Distance) (hν : ResamplesWindow β C ν)
    (hμ : ResamplesWindow β C μ) (hi : Invariant β μ C) (hu : Updates β D μ)
    {p : ℕ} {M : ℝ} (hp : Even p) (hp' : p ≠ 0) (hm : 0 ≤ M)
    (he : (∫ σ, i.score β ν D C σ ^ p ∂μ.toMeasure) ≤ M ^ p) :
    (∫ σ, i.score β μ D C σ ^ p ∂μ.toMeasure) ≤ (12 * M) ^ p := by
  let a := ∫ σ, i.score β ν D C σ ∂μ.toMeasure
  have hc := i.continuous_score β ν D C
  have hl (σ : SpinConfiguration 2) :
      i.score β μ D C σ ≤ 2 * i.score β ν D C σ + 2 * a + 0 :=
    (i.score_centered hν hμ hi hu σ).trans_eq (by unfold a; ring)
  have ha : (∫ _ : SpinConfiguration 2, a ^ p ∂μ.toMeasure) ≤ M ^ p := by
    rw [integral_const, probReal_univ, one_smul]
    exact ((hp.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow p).continuousOn
      isClosed_univ (ae_of_all μ.toMeasure fun _ => Set.mem_univ _)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hc.pow p).integrable_of_hasCompactSupport (.of_compactSpace _))).trans he
  exact (integral_three_power (g := fun _ => a) (a := 2) (b := 2) (c := 0) μ.toMeasure hp hp'
    hc continuous_const zero_le_two zero_le_two le_rfl hm hm
    (i.score_nonneg β μ D C) hl he ha).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
