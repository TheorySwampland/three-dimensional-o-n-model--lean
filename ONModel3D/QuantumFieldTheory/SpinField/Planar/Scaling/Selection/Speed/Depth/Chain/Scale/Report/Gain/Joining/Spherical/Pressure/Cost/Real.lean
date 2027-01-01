module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Origin

/-! Every atom of an admissible cluster lies on the same normalized real slice. -/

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

namespace Axis

variable (q : Axis g m O)

variable (t : Space.Vacuum.Parameters (g := g) O D R C L)

theorem real {x : V} (hx : ‖x‖ ≤ R+R) {i : g.Item} (hi : i ∈ atoms g.G g.S) :
    q.local_fee.atom t m.Y m.vacuum i (q.ι x) = embed E (c⁻¹ • q.image x i) := by
  rcases i with i|s
  · exact q.ordinary t (by rw [q.live]; exact inl_mem_disjSum.mp hi) x
  have hs := mem_powerset.mp (mem_filter.mp (inr_mem_disjSum.mp hi)).1
  refine (corrected q.local_fee t m.Y m.empty c⁻¹ hx hs).trans ?_
  rw [q.adjusted t hs]
  rfl

end Axis

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
