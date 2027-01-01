module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.EstimateLayer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Layer

/-! Two successive real layers are connected through a registered
complex transfer. Its output is measured in the actual parent norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R C L : ℝ}

namespace Layer

variable {g : Layer V}

open Fusion (Registration Exchange)
variable {h : Layer W}

structure Combine (g : Layer V) (h : Layer W) (R C L : ℝ) where
  scalar : ScalarField g R C L
  F : Type
  [norm : NormedAddCommGroup F]
  [complex : NormedSpace ℂ F]
  [complete : CompleteSpace F]
  π : F →L[ℝ] W
  contract : ‖π‖ ≤ 1
  proximity : Gas g.Item
  tracks : Tracks g.G proximity
  J : Type
  r : Registration (blocks proximity) (Translation.Vacuum.next proximity g.G g.S) h.H h.S J
  P : J → Type
  [pNorm : ∀ j, NormedAddCommGroup (P j)]
  [pComplex : ∀ j, NormedSpace ℂ (P j)]
  p : ∀ j, scalar.E → P j
  K : ∀ j, P j → g.A
  Y : Finset h.X → g.A →+ F
  site : Registration.BySite h.S Y
  analytic : ∀ z, ‖z‖ ≤ 5*R → ∀ j ∈ r.domain, AnalyticAt ℂ (p j) z
  B : ℝ
  sizing : r.Sizing id scalar.d scalar.B B
  priced : r.Priced K Y sizing.α sizing.l
  initial : ∀ z, ‖z‖ ≤ 5*R → sizing.Initial (scalar.weight z) scalar.rank (fun j => p j z)
  smooth : Cauchy.price R (2*(2*B)) ≤ C

attribute [instance] Combine.norm Combine.complex Combine.complete
  Combine.pNorm Combine.pComplex

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
