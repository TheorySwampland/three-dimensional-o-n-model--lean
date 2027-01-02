module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Dilation

/-! Pulling every tight reader back through the same dilation and translation yields exactly the required field support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement

open Critical MeasureTheory
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Reference (Reader)
open Shield.Lattice (axis_dist axis_mul)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Letter.Packet.Field.Annulus (region beyond)
open Recovery.Strong.Magnetic (info)
open scoped Classical

local notation "Φ" => Field 2

variable {a r Δ : ℝ} {x : Point 2} {z j : Site} {m u : ℕ}
    {B : Type} [Fintype B] {W : Reader B}

open Thermal.Bond.Single (field reciprocalScale)
open Recovery.Smooth.Exterior.Ball (origin)
open Letter.Packet.Field.Annulus (move_info)

theorem field_info (Δ : ℝ) (s : Spacing) {U V : Set (Point 2)}
    (hu : ∀ y, s.val⁻¹ • y ∈ U → y ∈ V) :
    @Measurable (Field 2) (Field 2) (info V) (info U) (field Δ s) := by
  unfold info
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info V
  refine Measurable.of_eval fun f => ?_
  let e := (Dilation.space (reciprocalScale s)).toHomeomorph
  have hc : HasCompactSupport ⇑(Dilation.pull (reciprocalScale s) f.val) :=
    f.property.1.comp_homeomorph e
  have h : tsupport ⇑(Dilation.pull (reciprocalScale s) f.val) ⊆ V :=
    fun y hy => hu y (f.property.2 (tsupport_comp_subset_preimage ⇑f.val e.continuous hy))
  exact measurable_const.mul (Recovery.Strong.Magnetic.evaluate hc h)

theorem signal (hw : Meet.Restart.Tight W) (Δ : ℝ) (s : Spacing) (x : Point 2)
    (z : Site) (b : B) :
    Measurable[info (cell s.val x z)]
      (fun ω => (W.sensor.read (field Δ s (Letter.Packet.Field.Annulus.move (-x) ω)) z).mass b) := by
  have hh := (hw.read z b).mono (Spherical.compact Metric.isClosed_closedBall) le_rfl
  let U := Metric.closedBall (Shield.Lattice.axis s.val z) (s.val/2)
  have hm : @Measurable (Field 2) (Field 2) (info U)
      (info (Metric.closedBall (origin z) (1/2))) (field Δ s) := by
    apply field_info
    intro y hy
    have hz : s.val • origin z = Shield.Lattice.axis s.val z := by
      funext i
      change s.val * (1*(z i:ℝ)) = s.val*(z i:ℝ)
      rw [one_mul]
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    have hb := mul_le_mul_of_nonneg_left hy s.property.le
    rw [← Real.norm_of_nonneg s.property.le,← norm_smul,smul_sub,
      Real.norm_of_nonneg s.property.le,smul_inv_smul₀ s.property.ne',hz] at hb
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact hb.trans_eq (by ring)
  exact (hh.comp hm).comp (move_info (-x) fun y hy => by
    rw [sub_neg_eq_add] at hy
    exact hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Placement
end
