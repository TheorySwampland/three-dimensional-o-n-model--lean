module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Face
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Zoom
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-! Place a time-zero insertion in an arbitrary translated and dilated
disk. The opening used to test the insertion shrinks along with
the disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real Set
open QFTInfra.Foundation (Point radius)
open Planar.Recovery.Plane.Footprint (planeLift)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Scalar (Test)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ c R : ℝ} {f g : RealTest}
    (T : Component Q Δ)

theorem affine_lift (w y : ℂ) (R : ℝ) :
    planeLift (R • y + w) = R • planeLift y + planeLift w := by
  ext i
  fin_cases i <;> simp [planeLift]

theorem Component.place_insertion (w y : ℂ) (s r : Spacing) :
    Vertex.place T.system (planeLift w) s (T.insertion r y) =
      s.val^3 • T.insertion (Dilation.mesh s r) (s.val • y + w) := by
  rw [Component.insertion,Component.insertion,affine_lift,map_neg,
    Vertex.place_shift,Vertex.scale_insertion,map_smul,Vertex.shift_insertion,smul_neg]

theorem Component.placed (w y : ℂ) (s : Spacing) (c : ℝ) (hf : HasCompactSupport ⇑f)
    (hg : HasCompactSupport ⇑g) {r u : Spacing} (hr : Clear r f) (hu : Clear u g)
    (he : Vertex.place T.system (planeLift w) s (packet T.system c f hf) = packet T.system c g hg) :
    T.density c f hf y = s.val^3 * T.density c g hg (s.val • y + w) := by
  let b : Spacing := ⟨min r.val (u.val / s.val),lt_min r.property (div_pos u.property s.property)⟩
  have h₁ : Clear b f := fun _ h => (min_le_left ..).trans_lt (hr _ h)
  have h₂ : Clear (Dilation.mesh s b) g := by
    intro x hx
    exact (show s.val * b.val ≤ u.val from
      (le_div_iff₀' s.property).mp (min_le_right ..)).trans_lt (hu x hx)
  rw [T.density_eq _ hf h₁,T.density_eq _ hg h₂,
    ← (Vertex.place T.system (planeLift w) s).inner_map_map,T.place_insertion,he,
    real_inner_smul_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
