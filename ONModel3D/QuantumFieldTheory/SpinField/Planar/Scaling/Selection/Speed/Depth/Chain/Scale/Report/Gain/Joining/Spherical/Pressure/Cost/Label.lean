module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Process

/-! Supply the normalized graph and vacuum, paying all local bounds from their previously established support prices. -/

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

namespace Axis
variable (q : Axis g m O) (t : Space.Vacuum.Parameters (g := g) O D R C L)
    (f : Process s E c e) (hc : (H + D) * (5*R) ≤ s.C)

def label (q : Axis g m O) (t : Space.Vacuum.Parameters (g := g) O D R C L)
    (f : Process s E c e) (hc : (H + D) * (5*R) ≤ s.C) :
    Space.Label q.local_fee t s (Hull E) (fun _ => Hull E) where
  Y := m.Y
  unit := m.vacuum
  norm := m.norm
  A := H
  nonneg := m.budget
  read := m.measured
  center := (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_of_le_one_right m.positive m.norm)) (mul_nonneg (by norm_num) t.radius.le)).trans hc
  map := f.op
  fee := f.fee
  cost := f.cost

def value (x : V) (j : J) : E :=
  if admitted g.G g.S (r.label j) then f.run j (fun i => q.image x i.val) else 0

end Axis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
