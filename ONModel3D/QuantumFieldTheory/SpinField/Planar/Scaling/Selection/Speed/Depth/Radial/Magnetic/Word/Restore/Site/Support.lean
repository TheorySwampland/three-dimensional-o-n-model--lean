module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation
import Mathlib.Tactic.Linarith

/-! The tagged observation is bounded and supported near its exact center.
At mesh one and a lattice center it reads the original survey marker. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Recovery.Letter
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open Letter.Packet.Field.Plane.Vertex (affine)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second)
open scoped Topology Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2}
    {W : Reader (A × Recovery.Letter.Tag.Bits)} {δ C : ℝ}
    {x y : Point 2} {r : Spacing} {i : Fin 2} {R : ℝ}

open Letter.Packet.Field.Plane.Vertex (affine_info)
open Recovery.Smooth.Exterior (core)
open Thermal.Bond.Single (field reciprocalScale)

theorem preserving (hc : Stress.ConformalLaw μ δ) (x : Point 2) (r : Spacing) :
    MeasurePreserving (affine δ x r) μ.toMeasure μ.toMeasure :=
  (Thermal.Bond.Single.preserves (Meet.Restart.scales hc) r).comp
    (Letter.Packet.Field.Annulus.move_preserving hc x)

theorem local_motif (ht : Meet.Restart.Tight W) :
    Measurable[info (within x (2*r.val))] (motif W δ x r i) := by
  have he : @Measurable (Field 2) (Field 2) (info (within x (2*r.val)))
      (info (core (1/2))) (affine δ x r) := by
    refine affine_info _ _ _ fun z hz => ?_
    change ‖r.val⁻¹ • (z-x)‖ ≤ 1/2 at hz
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr r.property).le,
      inv_mul_le_iff₀ r.property] at hz
    exact (Collision.Ring.radius_le_two_norm _).trans (by linarith only [hz])
  have hc : IsClosed (core (1/2)) := isClosed_le continuous_norm continuous_const
  let _ : MeasurableSpace (Field 2) := info (within x (2*r.val))
  exact Finset.measurable_sum _ fun b _ =>
    (((ht b).mono (Spherical.compact hc) le_rfl).comp he).mul measurable_const

theorem affine_unit (δ : ℝ) (x : Point 2) (ω : Field 2) :
    affine δ x unit ω = Letter.Packet.Field.Annulus.move x ω := by
  apply ContinuousLinearMap.ext
  intro g
  change (1:ℝ)^(δ-3) * Letter.Packet.Field.Annulus.move x ω
    (Dilation.pull (reciprocalScale unit) g) = _
  rw [Real.one_rpow,one_mul]
  apply congrArg (Letter.Packet.Field.Annulus.move x ω)
  apply SchwartzMap.ext
  intro y
  change g ((1:ℝ)⁻¹ • y) = _
  rw [inv_one,one_smul]

theorem motif_unit (W : Reader (A × Tag.Bits)) (δ : ℝ) (a : Signal.Mark) :
    motif W δ (Restore.center a) unit a.2.2 = Restore.read W a := by
  funext ω
  rw [motif,Function.comp_apply,affine_unit]
  rfl

theorem zoom_zero : Tendsto (fun n => (zoom n).val) atTop (𝓝 0) := by
  exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
