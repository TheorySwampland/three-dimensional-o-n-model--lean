module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Zoom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.Disjoint

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical Filter MeasureTheory Stress QFTInfra.Foundation
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Annulus.Symmetry.Physical.Translation (shift)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (flow)
open Thermal.Bond.Single (reciprocalScale)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Letter.Packet.Field.Radial.System Q Δ)
    {r R t : Spacing}
local notation "G" => magneticExtension (normalizedKernel Q)

theorem place_identity (F : Letter.Packet.Field.Radial.Ambient Q) :
    place s 0 unit F = F := by
  apply (place s 0 unit).injective
  rw [compose_scale,show Dilation.mesh unit unit = unit from Subtype.ext (one_mul 1)]

theorem place_exists (F : Letter.Packet.Field.Radial.interior Q 0 r) :
    ∃ P : Letter.Packet.Field.Radial.interior Q 0 unit, place s 0 r P.val = F.val := by
  let a := reciprocalScale r
  have h := scaled_chamber s a r F.property
  rw [show Dilation.mesh a r = unit from Subtype.ext (inv_mul_cancel₀ r.property.ne')] at h
  refine ⟨⟨_,h⟩,?_⟩
  change place s 0 r (place s 0 a F.val) = F.val
  rw [compose_scale,show Dilation.mesh r a = unit from Subtype.ext (mul_inv_cancel₀ r.property.ne')]
  exact place_identity s _

open Letter.Packet.Field.Radial

theorem moved (F : interior Q 0 r) (x : Point 2) :
    ∃ P : interior Q x r, P.val = Annulus.Symmetry.Physical.Translation.shift s x F.val ∧ inward s x r P = inward s 0 r F := by
  obtain ⟨P,hP⟩ := place_exists s F
  have hh : (⟨_,chamber_place s 0 r P.property⟩ : interior Q 0 r) = F := Subtype.ext hP
  refine ⟨⟨_,chamber_place s x r P.property⟩,?_,?_⟩
  · exact (place_shift s x r P.val).trans (congrArg (Annulus.Symmetry.Physical.Translation.shift s x) hP)
  · rw [inward_place,← hh,inward_place]

theorem expanded (F : interior Q 0 r) (x : Point 2)
    (hr : r.val = R.val * t.val) (ht : t.val ≤ 1) :
    ∃ P : interior Q x R, P.val = Annulus.Symmetry.Physical.Translation.shift s x F.val ∧
      inward s x R P = flow G Δ t.val (inward s 0 r F) := by
  obtain ⟨P,hP,h⟩ := moved s F x
  have hle : r.val ≤ R.val := hr.le.trans (mul_le_of_le_one_right R.property.le ht)
  exact ⟨⟨_,Shear.Net.Law.localSpace_mono _ _ hle P.property⟩,hP,
    (nested s x hr ht P).trans (congrArg (flow G Δ t.val) h)⟩

/-- Compare two translates of the same local reading at a common
radial aperture. The ambient norm need not decay. -/
theorem pair (F : interior Q 0 r) {x y : Point 2}
    (ht : t.val ≤ 1) (hd : 2*r.val < Critical.Interaction.radius (x-y)*t.val) :
    |⟪Annulus.Symmetry.Physical.Translation.shift s x F.val,Annulus.Symmetry.Physical.Translation.shift s y F.val⟫| ≤ ‖flow G Δ t.val (inward s 0 r F)‖ ^ 2 := by
  let R : Spacing := ⟨r.val / t.val,div_pos r.property t.property⟩
  have hr : r.val = R.val * t.val := (div_mul_cancel₀ _ t.property.ne').symm
  have hs : R.val + R.val < Critical.Interaction.radius (x-y) := by
    change r.val / t.val + r.val / t.val < _
    rw [← add_div,← two_mul]
    exact (div_lt_iff₀ t.property).mpr hd
  obtain ⟨P,hP,hP'⟩ := expanded s F x hr ht
  obtain ⟨U,hU,hU'⟩ := expanded s F y hr ht
  rw [← hP,← hU, sq]
  simpa only [hP',hU'] using disjoint s hs P U

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
