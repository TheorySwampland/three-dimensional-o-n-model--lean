module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Layer

/-! The scalar occupied-support readings have the same local
activity bound on the whole complex ball. -/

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

structure ScalarField (g : Layer V) (R C L : ℝ) where
  E : Type
  [norm : NormedAddCommGroup E]
  [complex : NormedSpace ℂ E]
  ι : V →L[ℝ] E
  contract : ‖ι‖ ≤ 1
  a : V → Finset g.X → ℝ
  weight : E → Finset g.X → ℂ
  cells : Finset g.X
  N : g.X → Finset g.X
  d : Finset g.X → ℕ
  B : ℝ
  rank : Finset g.X → ℕ
  separate : Set.InjOn rank ↑g.S
  radius : 0 < R
  volume : cells.card ≤ g.count
  occupied : ∀ i ∈ g.S, ∃ x ∈ cells, x ∈ i
  nonneg : 0 ≤ B
  restriction : ∀ x, ‖x‖ ≤ 5*R → weight (ι x) = fun i => (a x i : ℂ)
  even : ∀ x, a (g.sign x) = a x
  zero : a 0 = 0
  analytic : ∀ i ∈ g.S, ∀ z, ‖z‖ ≤ 5*R → AnalyticAt ℂ (fun y => weight y i) z
  small : ∀ z, ‖z‖ ≤ 5*R → Local g.G g.S id N d B (weight z)
  smooth : Cauchy.price R (3/2 * B) ≤ C
  slope : 2*(3/2 * B)/R ≤ L

attribute [instance] ScalarField.norm ScalarField.complex

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
