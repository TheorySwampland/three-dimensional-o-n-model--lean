module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion.Square

/-! Normalize a radial reading at its own geometric scale without changing the response vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion

open Critical MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (affine preserving place inward_place)
open Letter.Packet.Field.Annulus (Local move move_zero)
open Recovery.Strong.Magnetic (record info info_le info_mono evaluate)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Layer.Match.Sphere (unit)
open Recovery.Relay.Label (clip clip_nonneg clip_le_one clip_eq)
open Thermal.Bond.Single (field reciprocalScale field_mul)
open scoped RealInnerProductSpace Classical

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
    {X Y : Field 2 → ℝ} {U V : Set (Point 2)} {r : Spacing}
local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

theorem reset_field (Δ : ℝ) (r : Spacing) (ω : Field 2) :
    field Δ (reciprocalScale r) (affine Δ 0 r ω) = ω := by
  have he : Dilation.mesh (reciprocalScale r) r = unit := by
    apply Subtype.ext
    exact inv_mul_cancel₀ r.property.ne'
  rw [affine,Function.comp_apply,move_zero,← field_mul,he]
  have ha := Depth.Radial.Magnetic.Word.Restore.SiteData.affine_unit Δ 0 ω
  rwa [affine,Function.comp_apply,move_zero] at ha

theorem normalized_read (hx : Local r X)
    (hy : Local unit (X ∘ field Δ (reciprocalScale r))) :
    hx.read s = hy.read s := by
  have he : hx.vector s = ⟨_,Plane.Vertex.chamber_place s 0 r (hy.vector s).property⟩ := by
    apply Subtype.ext
    apply Lp.ext
    refine (hx.represents s).trans (EventuallyEq.symm ?_)
    refine (Lp.coeFn_compMeasurePreserving _ (preserving s 0 r)).trans ?_
    refine ((preserving s 0 r).quasiMeasurePreserving.ae_eq_comp (hy.represents s)).trans ?_
    exact .of_forall fun ω => congrArg X (reset_field Δ r ω)
  rw [Annulus.Local.read,he]
  exact inward_place s 0 r (hy.vector s)

theorem scale_square (hx : Local r X)
    (hy : Local unit (X ∘ field Δ (reciprocalScale r)))
    (h : Doubles Δ (X ∘ field Δ (reciprocalScale r)) Y)
    (hu : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    ‖hx.read s‖^2 =
      ∫ ω, X (field Δ (reciprocalScale r) ω) * Y ω ∂ρ := by
  rw [normalized_read s hx hy]
  exact h.read_square s hy hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion
end
