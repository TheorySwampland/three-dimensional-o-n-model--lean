module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Signal
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-! Average the observation noise only after computing the squared
posterior norm. This increases the quadratic prediction score. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open StatisticalMechanics MeasureTheory
open Equator.Window.Ramp
open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Displacement
open Report.White.Predict (Coord collect vector continuous_vector)

variable {ν : Channel.State} {X : ℝ} {Y : Panel}
    {F : Channel.Field → ℝ} {q : Report.Gaussian.Table (Coord Y) → ℝ}

theorem denoise (hf : Test F 1) (hq : Test q 1)
    (he : (∫ p, F p.1.1 * q (collect Y p.1) ∂Magnetic.law ν X ∅) =
      ∫ p, q (collect Y p.1) * q (collect Y p.1) ∂Magnetic.law ν X ∅) :
    let g := fun σ => Report.Gaussian.smooth q (vector X Y σ)
    (∫ p, q (collect Y p.1) * q (collect Y p.1) ∂Magnetic.law ν X ∅) ≤
      2 * (∫ σ, F σ * g σ ∂ν.toMeasure) - (∫ σ, g σ * g σ ∂ν.toMeasure) := by
  intro g
  let γ := Report.Gaussian.law (Coord Y)
  have h₁ := signal ν X Y (G := fun σ z => F σ * q z)
    ((hf.comp measurable_fst).mul (hq.comp measurable_snd))
  simp only [integral_const_mul] at h₁
  have h₂ := signal ν X Y (G := fun _ z => q z * q z)
    ((hq.mul hq).comp measurable_snd)
  have hg : Test g 1 := (Report.Gaussian.smooth_test hq).comp (continuous_vector X Y).measurable
  have hr := (Report.Gaussian.smooth_test (hq.mul hq)).comp (continuous_vector X Y).measurable
  have hi : (∫ σ, g σ * g σ ∂ν.toMeasure) ≤
      ∫ σ, ∫ w, q (w + vector X Y σ) * q (w + vector X Y σ) ∂γ ∂ν.toMeasure := by
    refine integral_mono ((hg.mul hg).integrable _) (hr.integrable _) fun σ => ?_
    have hw := hq.comp (measurable_id.add (measurable_const (a := vector X Y σ)))
    have hm : MemLp (fun w => q (w + vector X Y σ)) 2 γ :=
      MemLp.of_bound hw.1.aestronglyMeasurable 1 (.of_forall fun z =>
        (Real.norm_eq_abs _).trans_le (hw.2 z))
    simpa only [sq] using! Stiffness.Stem.sq_integral_le hm
  have hh : (∫ p, q (collect Y p.1) * q (collect Y p.1) ∂Magnetic.law ν X ∅) =
      ∫ σ, F σ * g σ ∂ν.toMeasure := he.symm.trans h₁
  linarith only [hi.trans_eq h₂.symm, hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
