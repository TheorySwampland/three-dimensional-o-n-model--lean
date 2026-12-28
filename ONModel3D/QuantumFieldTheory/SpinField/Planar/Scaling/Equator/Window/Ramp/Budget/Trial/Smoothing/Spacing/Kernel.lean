module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing.Jump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize

/-! A repeated spatial displacement commutes with the conditional
expectation at a fixed wall. Inserting a smaller resampling region
gives an upper bound on its first absolute moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Stress.Fixed
open Stress.Fixed.Shell (mirror mirror_nonneg)
open Plan.Scale (State Growth)
open LayerBridge.Surface (Updates)
open LayerBridge.Exterior (updates_kernel)
open Relay.Recover (response)

variable {ν : State} {r s b n k h l : ℕ} {B C α : ℝ} {u : Site}
    {ι : Type} [Fintype ι] {X : ι → Observable}

variable {D E : Finset Site} {F : Observable}

theorem nested (hν : Updates betaChi D ν) (he : E ⊆ D) (hF : IsBoundedObservable F) :
    (∫ σ, |gibbsAverage D F σ| ∂ν.toMeasure) ≤
      ∫ σ, |gibbsAverage E F σ| ∂ν.toMeasure := by
  have hi := ((hF.gibbsAverage E).integrable ν).abs
  rw [hν.integral hi]
  refine integral_mono ((hF.gibbsAverage D).integrable ν).abs (hν.integrable hi) fun σ => ?_
  change |∫ τ, F τ ∂(updateLaw betaChi D σ).toMeasure| ≤ _
  rw [(updates_kernel betaChi he σ).integral (hF.integrable _)]
  exact abs_integral_le_integral_abs

theorem derivative (hf : Continuous F) (o : Site) (d b : ℕ) (u : Site)
    (σ : SpinConfiguration 2) (x : Site) :
    ((fwdDiff u)^[b] (response o d F σ)) x =
      gibbsAverage (move o (box d)) (jump u b F ∘ shift (o+x)) σ := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    let π := updateLaw betaChi (move o (box d)) σ
    have hi (y) : Integrable (jump u b F ∘ shift y) π.toMeasure :=
      ((IsBoundedObservable.of_continuous (continuous_jump hf b u)).translate y).integrable π
    rw [Function.iterate_succ_apply',fwdDiff,ih,ih]
    unfold gibbsAverage
    rw [← integral_sub (hi (o + (x+u))) (hi (o+x))]
    refine integral_congr_ae (.of_forall fun τ => ?_)
    have he : shift (o+(x+u)) τ = shift u (shift (o+x) τ) := by
      funext i
      simp only [shift,add_assoc]
    simp only [Pi.sub_apply,Function.comp_apply,he,jump]

theorem derivative_zero (hf : Continuous F) (o : Site) (d b : ℕ) (u : Site)
    (σ : SpinConfiguration 2) :
    ((fwdDiff u)^[b] (response o d F σ)) 0 =
      gibbsAverage (move o (box d)) (jump u b F ∘ shift o) σ := by
  rw [derivative hf,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing
end
