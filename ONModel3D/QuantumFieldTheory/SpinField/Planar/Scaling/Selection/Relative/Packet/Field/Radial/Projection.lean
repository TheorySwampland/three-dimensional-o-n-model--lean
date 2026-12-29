module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System

/-! Two contractive maps to the radial space, one from each
side of a round sphere. They act on the closed magnetic spaces,
including observables built from overlapping windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial

open Critical MeasureTheory QFTInfra.Foundation Stress
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Shear.Net
open Stress.Shear.Net.Window (Atom reflected placed radial)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ) (x : Point 2) (r : Spacing)

def inward (s : System Q Δ) (x : Point 2) (r : Spacing) : interior Q x r →L[ℝ] space Q Δ :=
  Stress.Shear.Net.Packet.linear (Window.placed_total s.regular s.moments Δ x r)
    fun b : Atom => radial (normalizedKernel Q) Δ b.val

def outward : exterior s x r →L[ℝ] space Q Δ :=
  Current.Lattice.Unique.image (normalizedKernel Q) s.regular.products Δ x r

theorem cross (a b : Atom) :
    ⟪radial (normalizedKernel Q) Δ a.val,radial (normalizedKernel Q) Δ b.val⟫ =
      ⟪placed s.regular.products Δ x r a,reflected s.regular.products Δ x r b⟫ :=
  Window.cross s.regular.products s.moments s.normalized s.geometry.conformal x r a b

theorem cross_reverse (a b : Atom) :
    ⟪radial (normalizedKernel Q) Δ a.val,radial (normalizedKernel Q) Δ b.val⟫ =
      ⟪reflected s.regular.products Δ x r a,placed s.regular.products Δ x r b⟫ := by
  rw [real_inner_comm,real_inner_comm (placed _ _ _ _ b)]
  exact cross s x r b a

theorem inward_norm (P : interior Q x r) : ‖inward s x r P‖ ≤ ‖P‖ :=
  Stress.Shear.Net.Packet.linear_norm (V := fun b : Atom => radial (normalizedKernel Q) Δ b.val)
    (Window.placed_total s.regular s.moments Δ x r)
    (Window.reflected_isometry _ s.normalized x r) (cross s x r) P

theorem outward_norm (F : exterior s x r) : ‖outward s x r F‖ ≤ ‖F‖ :=
  Stress.Shear.Net.Packet.linear_norm (V := fun b : Atom => radial (normalizedKernel Q) Δ b.val)
    rfl (fun a b => (Window.reflected_isometry s.regular.products s.normalized x r a b).symm)
    (cross_reverse s x r) F

theorem inward_single (P : interior Q x r) (a : Atom)
    (hP : (P : Ambient Q) = placed s.regular.products Δ x r a) :
    inward s x r P = radial (normalizedKernel Q) Δ a.val :=
  Stress.Shear.Net.Packet.single (V := fun b : Atom => radial (normalizedKernel Q) Δ b.val)
    (Window.placed_total s.regular s.moments Δ x r)
    (Window.reflected_isometry _ s.normalized x r) (cross s x r) P a hP

theorem inward_inner (P : interior Q x r) (b : Atom) :
    ⟪(P : Ambient Q),reflected s.regular.products Δ x r b⟫ =
      ⟪inward s x r P,radial (normalizedKernel Q) Δ b.val⟫ :=
  Stress.Shear.Net.Packet.test (V := fun a : Atom => radial (normalizedKernel Q) Δ a.val)
    (Window.placed_total s.regular s.moments Δ x r)
    (Window.reflected_isometry _ s.normalized x r) (cross s x r) P
    (fun a => (cross s x r a b).symm)

theorem pairing (P : interior Q x r) (F : exterior s x r) :
    ⟪(P : Ambient Q),(F : Ambient Q)⟫ = ⟪inward s x r P,outward s x r F⟫ := by
  rw [real_inner_comm,real_inner_comm (outward s x r F)]
  refine Stress.Shear.Net.Packet.test (V := fun b : Atom => radial (normalizedKernel Q) Δ b.val)
    rfl (fun a b => (Window.reflected_isometry s.regular.products s.normalized x r a b).symm)
    (cross_reverse s x r) F ?_
  intro b
  rw [real_inner_comm,real_inner_comm (inward s x r P)]
  exact inward_inner s x r P b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Radial
end
