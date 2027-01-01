module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Label

/-! A real operation on input clusters with its chosen complex extension and local budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Finset Real
open Acceleration.Scalar
open Spherical.Projection (Canvas)
open Spherical.Projection.Carrier
open scoped Classical

variable {X G E : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {b p c D H : ℝ}

open Reference Translation.Vacuum
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Layer V}
    [Fintype g.X] {u : Canvas g.X} {m : Gauge u G E k b p c D H}
    {O : g.X → Finset g.X} {R C L : ℝ}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F₀ : Gas g.Item}
    {r : Fusion.Registration (blocks F₀) (Translation.Vacuum.next F₀ g.G g.S) h.H h.S J}
    {B e : ℝ} {s : r.Sizing id (Geometry.rate k) (D*(5*R)) B}

structure Process (s : r.Sizing id (Geometry.rate k) (D*(5*R)) B)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (c e : ℝ) where
  op : ∀ j, ContinuousMultilinearMap ℂ (fun _ : r.label j => Hull E) (Hull E)
  run : ∀ j, (↥(r.label j) → E) → E
  fee : ∀ j ∈ r.domain, 0 ≤ s.fee j
  cost : ∀ j ∈ r.domain, ‖op j‖ ≤ s.fee j * s.R^(r.label j).card
  real : ∀ j ∈ r.domain, ∀ x : ↥(r.label j) → E,
    op j (fun i => embed E (c⁻¹ • x i)) = embed E (e • run j x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
