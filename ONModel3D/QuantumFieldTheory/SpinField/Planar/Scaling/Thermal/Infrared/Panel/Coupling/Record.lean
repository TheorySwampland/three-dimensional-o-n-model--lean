module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Noise
import Mathlib.MeasureTheory.Integral.Prod

/-! Read the joint spin and report law back on the original product
space. The panel coordinates select independent standard Gaussians,
and the spin configuration fixes their additive displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report White.Predict
open Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

abbrev draws (Y : Ramp.Panel) (w : Ramp.White.Tag → Ramp.Channel.Vector) :=
  fun i : Coord Y => w (label Y i.1) i.2

theorem draws_preserving (Y : Ramp.Panel) :
    MeasurePreserving (draws Y) Ramp.White.noise (Gaussian.law (Coord Y)) :=
  sample_noise (label Y)

theorem panel_eq (X : ℝ) (Y : Ramp.Panel) (p : Ramp.White.Sample) :
    Ramp.White.panel Y (Ramp.White.record X p).2 = draws Y p.2 + vector X Y p.1 := by
  funext i
  exact add_comm _ _

theorem noise_mean (X : ℝ) (Y : Ramp.Panel) (σ : Ω)
    {q : Gaussian.Table (Coord Y) → ℝ} (hq : Test q 1) :
    (∫ w, q (draws Y w + vector X Y σ) ∂Ramp.White.noise) =
      Gaussian.smooth q (vector X Y σ) := by
  have hh := (hq.comp (measurable_id.add (measurable_const (a := vector X Y σ)))).1
  exact (integral_map (draws_preserving Y).measurable.aemeasurable hh.aestronglyMeasurable).symm.trans
    (by rw [(draws_preserving Y).map_eq];rfl)

theorem by_noise (ν : ProbabilityMeasure Ω) (X : ℝ) {f : Ramp.White.Sample → ℝ}
    {C : ℝ} (hf : Test f C) :
    (∫ p, f p ∂Ramp.White.law ν X) =
      ∫ σ, ∫ w, f (Ramp.White.record X (σ,w)) ∂Ramp.White.noise ∂ν.toMeasure := by
  rw [Ramp.White.law,integral_map (Ramp.White.measurable_record X).aemeasurable
    hf.1.aestronglyMeasurable]
  exact integral_prod _ ((hf.comp (Ramp.White.measurable_record X)).integrable _)

theorem record (ν : ProbabilityMeasure Ω) (X : ℝ) (Y : Ramp.Panel) {Z : Ω → ℝ}
    {q : Gaussian.Table (Coord Y) → ℝ} (hz : Test Z 1) (hq : Test q 1) :
    (∫ p, Z p.1 * q (Ramp.White.panel Y p.2) ∂Ramp.White.law ν X) =
      ∫ σ, Z σ * Gaussian.smooth q (vector X Y σ) ∂ν.toMeasure := by
  refine (by_noise ν X ((hz.comp measurable_fst).mul
    (hq.comp ((Ramp.White.measurable_panel Y).comp measurable_snd)))).trans ?_
  apply integral_congr_ae
  filter_upwards with σ
  simp only [Function.comp_apply,panel_eq]
  change (∫ w, Z σ * q (draws Y w + vector X Y σ) ∂Ramp.White.noise) = _
  rw [integral_const_mul,noise_mean X Y σ hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel
end
