module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Rate

/-! The real input on a graph support gives a complex current vector and an even scalar test. -/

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

set_option synthInstance.maxHeartbeats 150000
structure Axis (g : Layer V) [Fintype g.X] {u : Canvas g.X} (m : Gauge u G E k b p c D H)
    (O : g.X → Finset g.X) where
  live : u.live = g.S
  volume : Fintype.card g.X ≤ g.count
  adjacent : ∀ x y, g.H.clash x y → y ∈ O x
  port : Upper u (fun _ => Hull G) V
  pick : Finset g.X → V → G
  coordinate : ∀ i ∈ u.live, ∀ x, u.atSet ℂ (fun _ => Hull G) i (port.map x) = embed G (pick i x)
  even : ∀ i ∈ u.live, ∀ x, m.read i (pick i (g.sign x)) = m.read i (pick i x)

namespace Axis

variable (q : Axis g m O)

abbrev ι := q.port.map

theorem scalar {i : Finset g.X} (hi : i ∈ u.live) (x : V) :
    Space.scalar u m.a (q.ι x) i = (scale b p k i.card (m.read i) (q.pick i x) : ℂ) :=
  (congrArg (m.a i) (q.coordinate i hi x)).trans (test_embed _ _)

theorem local_fee :
    Space.Vacuum g u m.a q.ι (Geometry.rate k) O D where
  live := q.live
  volume := q.volume
  adjacent := q.adjacent
  size i _ := Nat.le_mul_of_pos_left _ m.tick
  nonneg := m.positive
  priced := m.priced
  contract := q.port.bound
  real x _ hi := by rw [q.scalar hi,Complex.ofReal_im]
  even x i hi := by
    rw [q.scalar hi,q.scalar hi,scale,_root_.smul_apply,_root_.smul_apply,q.even i hi]

end Axis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
