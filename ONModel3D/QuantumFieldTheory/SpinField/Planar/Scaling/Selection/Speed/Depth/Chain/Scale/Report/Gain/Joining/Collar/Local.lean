module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! An observed letter uses the field only in the open annulus.
Translate and dilate each compact magnetic test on the same grid
as the conditional sampling kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar

open Filter Finset Reference
open scoped Classical Topology

open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Letter.Packet.Field.Annulus (within beyond band)
open Division (Covers)

variable {i : Site} {n k : ℕ} {R : ℝ}

local notation "ρ" => QFTInfra.Foundation.radius (d := 2)

open MeasureTheory Critical
open Recovery.Smooth.Exterior (core information)
open Recovery.Strong.Magnetic (info)
open Recovery.Letter.Restart (wide)

theorem ball_inside (hi : i ∈ annulus R n) :
    Metric.closedBall (Division.center n i) ((1/2)/(width n:ℝ)) ⊆ band 0 R := by
  intro x hx
  rw [Metric.mem_closedBall,dist_eq_norm,le_div_iff₀ (mesh_pos n)] at hx
  have ht := annulus_mem.mp hi
  rw [← scaled n] at ht
  have h₁ : ρ x ≤ 2*‖x - Division.center n i‖ + ρ (Division.center n i) := by
    refine le_trans ?_ (add_le_add (Collision.Ring.radius_le_two_norm _) le_rfl)
    rw [Stress.Geometry.interaction_radius]
    simpa only [sub_add_cancel] using Network.Mobius.radius_triangle (x-Division.center n i) (Division.center n i)
  have h₂ : ρ (Division.center n i) ≤ 2*‖x - Division.center n i‖ + ρ x := by
    rw [norm_sub_rev]
    refine le_trans ?_ (add_le_add (Collision.Ring.radius_le_two_norm _) le_rfl)
    rw [Stress.Geometry.interaction_radius]
    simpa only [sub_add_cancel] using Network.Mobius.radius_triangle (Division.center n i-x) x
  have hu := mul_le_mul_of_nonneg_right h₁ (mesh_pos n).le
  have hl := mul_le_mul_of_nonneg_right h₂ (mesh_pos n).le
  simp only [band,Set.mem_ofPred_eq,sub_zero,Stress.Geometry.interaction_radius]
  constructor
  · apply lt_of_mul_lt_mul_right _ (mesh_pos n).le
    linarith only [hx,ht.1,hl]
  · apply lt_of_mul_lt_mul_right _ (mesh_pos n).le
    linarith only [hx,ht.2,hu]

theorem location (hi : i ∈ annulus R n) {A : Type} [Fintype A]
    {W : Reader A} (h : Meet.Restart.Tight W) (Δ : ℝ) (b : A) :
    Measurable[info (band 0 R)] fun ω => ((Noise.fine Δ n W).read ω i).mass b := by
  suffices ht : @Measurable (Field 2) (Field 2) (info (band 0 R))
      (information (core (1/2))) (fun ω => (Letter.Packet.Sensor.D Δ n ω).comp
        (Reference.translate i)) from (h b).comp ht
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info (band 0 R)
  refine Measurable.of_eval fun g => ?_
  let f := Dilation.pull (wide n) (Reference.translate i g.val)
  have hs : tsupport ⇑f ⊆ Metric.closedBall (Division.center n i) ((1/2)/(width n:ℝ)) := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_eq_norm,le_div_iff₀' (mesh_pos n)]
    have hu : (width n:ℝ) • x - embed i = (width n:ℝ) • (x - Division.center n i) := by
      rw [smul_sub,Division.center,smul_smul,mul_inv_cancel₀ (mesh_pos n).ne',one_smul]
    by_contra hn
    apply hx
    change g.val ((width n:ℝ) • x - embed i) = 0
    apply g.property
    change ¬ ‖(width n:ℝ) • x - embed i‖ ≤ 1/2
    rwa [hu,norm_smul,Real.norm_of_nonneg (mesh_pos n).le]
  have hc : HasCompactSupport ⇑f :=
    (isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hs
  exact Measurable.const_mul (Recovery.Strong.Magnetic.evaluate hc (hs.trans (ball_inside hi))) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Collar
end
