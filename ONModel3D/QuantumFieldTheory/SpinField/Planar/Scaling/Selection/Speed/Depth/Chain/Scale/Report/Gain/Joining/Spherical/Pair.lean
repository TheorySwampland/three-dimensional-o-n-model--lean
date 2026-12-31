module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Geometry

/-! Identify the pairing across an arbitrary sphere by testing
compact magnetic windows. Both maps contract the ordinary second norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial)
open Stress.Insertion.Radial (BoundedOrbit)
open Current.Lattice.Unique (regionSpace)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

variable (s : Data Q K Δ) (x : Point 2) (r : Spacing)

def inward (s : Data Q K Δ) (x : Point 2) (r : Spacing) : Inner Q x r →L[ℝ] Hall K Δ :=
  Stress.Shear.Net.Packet.linear (placed_total s x r)
    fun b : Atom => radial K Δ b.val

def outward : Outer s x r →L[ℝ] Hall K Δ :=
  Current.Lattice.Unique.image K s.products Δ x r

theorem cross (a b : Atom) :
    ⟪radial K Δ a.val,radial K Δ b.val⟫ =
      ⟪placed s.products Δ x r a,reflected s.products Δ x r b⟫ :=
  Window.cross s.products s.moments s.covariance s.conformal x r a b

theorem cross_reverse (a b : Atom) :
    ⟪radial K Δ a.val,radial K Δ b.val⟫ =
      ⟪reflected s.products Δ x r a,placed s.products Δ x r b⟫ := by
  rw [real_inner_comm,real_inner_comm (placed _ _ _ _ b)]
  exact cross s x r b a

theorem inward_norm (P : Inner Q x r) : ‖inward s x r P‖ ≤ ‖P‖ :=
  Stress.Shear.Net.Packet.linear_norm (V := fun b : Atom => radial K Δ b.val)
    (placed_total s x r)
    (Window.reflected_isometry _ s.covariance x r) (cross s x r) P

theorem outward_norm (F : Outer s x r) : ‖outward s x r F‖ ≤ ‖F‖ :=
  Stress.Shear.Net.Packet.linear_norm (V := fun b : Atom => radial K Δ b.val)
    rfl (fun a b => (Window.reflected_isometry s.products s.covariance x r a b).symm)
    (cross_reverse s x r) F

theorem inward_single (P : Inner Q x r) (a : Atom)
    (hP : (P : Ambient Q) = placed s.products Δ x r a) :
    inward s x r P = radial K Δ a.val :=
  Stress.Shear.Net.Packet.single (V := fun b : Atom => radial K Δ b.val)
    (placed_total s x r)
    (Window.reflected_isometry _ s.covariance x r) (cross s x r) P a hP

theorem inward_inner (P : Inner Q x r) (b : Atom) :
    ⟪(P : Ambient Q),reflected s.products Δ x r b⟫ =
      ⟪inward s x r P,radial K Δ b.val⟫ :=
  Stress.Shear.Net.Packet.test (V := fun a : Atom => radial K Δ a.val)
    (placed_total s x r)
    (Window.reflected_isometry _ s.covariance x r) (cross s x r) P
    (fun a => (cross s x r a b).symm)

theorem pairing (P : Inner Q x r) (F : Outer s x r) :
    ⟪(P : Ambient Q),(F : Ambient Q)⟫ = ⟪inward s x r P,outward s x r F⟫ := by
  rw [real_inner_comm,real_inner_comm (outward s x r F)]
  refine Stress.Shear.Net.Packet.test (V := fun b : Atom => radial K Δ b.val)
    rfl (fun a b => (Window.reflected_isometry s.products s.covariance x r a b).symm)
    (cross_reverse s x r) F ?_
  intro b
  rw [real_inner_comm,real_inner_comm (inward s x r P)]
  exact inward_inner s x r P b

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
