module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Gauge

/-! Read the real scalar and centered graph directly in the complex support coordinates. -/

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

namespace Gauge

variable {u : Canvas X} (m : Gauge u G E k b p c D H)

theorem center (i : Finset X) (x : G) :
    m.Y i (embed G x) - m.a i (embed G x) • m.vacuum =
      embed E (c⁻¹ • scale b p k i.card (m.take i - (m.read i).smulRight m.empty) x) := by
  rw [a,test_embed]
  exact Spherical.Projection.Carrier.center (m.take i) m.empty (m.read i) x

theorem evaluate {i : Finset X} (hi : i ∈ u.live) (x : ↥(u.space ℝ (fun _ => G))) :
    Space.scalar u m.a (u.extend (fun _ => G) x) i =
      (scale b p k i.card (m.read i) (u.atSet ℝ (fun _ => G) i x) : ℂ) := by
  have he := (Canvas.form (fun _ : Finset X => G)).read_extension u x hi
  change u.atSet ℂ (fun _ => Hull G) i (u.extend (fun _ => G) x) =
    embed G (u.atSet ℝ (fun _ => G) i x) at he
  exact (congrArg (m.a i) he).trans (test_embed _ _)

end Gauge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
