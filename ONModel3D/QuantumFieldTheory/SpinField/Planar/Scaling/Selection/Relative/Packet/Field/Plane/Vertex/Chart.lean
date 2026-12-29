module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Isometry

/-! The isometric realization holds at every positive radius and
center. It intertwines both inward and outward readings with the
same vector of the radial Hilbert space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open Critical.Interaction (radius)
open NonGaussian (betaChi)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

variable (x : Point 2) (r : Spacing)

theorem inward_place (F : Radial.interior Q 0 unit) :
    Radial.inward s x r ⟨_,chamber_place s x r F.property⟩ =
      Radial.inward s 0 unit F := by
  apply ext s
  intro a
  have he := (place s x r).inner_map_map F.val (outside s unit a).val
  rw [place_outside] at he
  exact (Radial.inward_inner s x r _ a).symm.trans
    (he.trans (Radial.inward_inner s 0 unit F a))

theorem outward_place (F : Radial.exterior s 0 unit) :
    Radial.outward s x r ⟨_,remote_place s x r F.property⟩ =
      Radial.outward s 0 unit F := by
  apply ext s
  intro a
  let U : Radial.interior Q x r := ⟨_,chamber_place s x r (inside s unit a).property⟩
  let V : Radial.exterior s x r := ⟨_,remote_place s x r F.property⟩
  have hu : Radial.inward s x r U = atom Q Δ a :=
    Radial.inward_single s x r U a (place_inside s x r a)
  have he : ⟪U.val,V.val⟫ = ⟪(inside s unit a).val,F.val⟫ :=
    (place s x r).inner_map_map _ _
  rw [Radial.pairing s x r,Radial.pairing s 0 unit,hu,read_inside] at he
  exact (real_inner_comm ..).trans (he.trans (real_inner_comm ..))

variable (h : Joint Q)

def chart (h : Joint Q) (x : Point 2) (r : Spacing) :
    space Q Δ →ₗᵢ[ℝ] Radial.Ambient Q :=
  (place s x r).comp (realize s h)

theorem chart_inside (z : space Q Δ) :
    chart s h x r z ∈ Radial.interior Q x r :=
  chamber_place s x r (interior s h ((identify s h).symm z)).property

theorem chart_outside (z : space Q Δ) :
    chart s h x r z ∈ Radial.exterior s x r :=
  remote_place s x r (exterior s h ((identify s h).symm z)).property

theorem chart_inward (z : space Q Δ) :
    Radial.inward s x r ⟨_,chart_inside s x r h z⟩ = z :=
  (inward_place s x r (interior s h ((identify s h).symm z))).trans
    ((identify s h).apply_symm_apply z)

theorem chart_outward (z : space Q Δ) :
    Radial.outward s x r ⟨_,chart_outside s x r h z⟩ = z :=
  (outward_place s x r (exterior s h ((identify s h).symm z))).trans
    ((common s h _).1.symm.trans ((identify s h).apply_symm_apply z))

theorem chart_inner (z : space Q Δ) (X : Radial.interior Q x r) :
    ⟪X.val,chart s h x r z⟫ = ⟪Radial.inward s x r X,z⟫ :=
  (Radial.pairing s x r X ⟨_,chart_outside s x r h z⟩).trans (by rw [chart_outward])

theorem chart_outer (z : space Q Δ) (X : Radial.exterior s x r) :
    ⟪chart s h x r z,X.val⟫ = ⟪z,Radial.outward s x r X⟫ :=
  (Radial.pairing s x r ⟨_,chart_inside s x r h z⟩ X).trans (by rw [chart_inward])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
