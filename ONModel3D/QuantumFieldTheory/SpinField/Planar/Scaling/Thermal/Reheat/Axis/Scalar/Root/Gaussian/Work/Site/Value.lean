module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Site.Weight

/-! Keep the spectator fixed when translating the centered thermal response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stokes

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response
open Response.Root (displacement localTable)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential fullWeights localPair report)

variable {β : ℝ} {ν : Grid.Law} {h : ℝ}

theorem site (hν : Detect.Row β ν)
    (W : Grid.Window) (H : Grid.Marks) (k n : ℕ) (hh : 0 < h) (M : ℝ)
    (a : Site) (t : Grid.Net.Public H) (A : Potential) (σ : SpinConfiguration 2) :
    let P := Grid.Net.plan W ν H k (n*h) M
    Grid.centered ν (Probe.mean (report ν (localTable ν W H k n h M a t) A (h*M))) σ =
    Grid.centered ν (Response.Root.root ν M
      (fullWeights P (displacement H n) h (position (mesh n) a) A t) (P.data t))
        (Posterior.shift a σ) :=
  centered_place hν _ a hh M _ _ A σ

theorem site_integral (hν : Detect.Row β ν)
    (W : Grid.Window) (H : Grid.Marks) (k n : ℕ) (hh : 0 < h) (M : ℝ)
    (a : Site) (t : Grid.Net.Public H) (A : Potential) (X : Observable) :
    (∫ σ, Grid.centered ν (Probe.mean (report ν (localTable ν W H k n h M a t) A (h*M))) σ *
      X σ ∂ν.toMeasure) = localPair ν W H k n h M A a X t :=
  integral_congr_ae (.of_forall fun σ => congrArg (· * X σ) (site hν W H k n hh M a t A σ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Stokes
end
