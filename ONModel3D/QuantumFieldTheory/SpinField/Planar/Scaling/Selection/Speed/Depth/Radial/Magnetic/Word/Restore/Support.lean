module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! A translated letter uses only the magnetic record of its closed unit cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {A : Type} [Fintype A] {m g : ℕ}

open Recovery.Smooth.Exterior (information)
open Meet.Restart (Tight)

theorem cell_mass {B : Type} [Fintype B] {W : Reader B}
    (ht : Tight W) (d : Site) (b : B) :
    Measurable[info (Metric.closedBall (embed d) (1/2))]
      (fun ω => (W.sensor.read ω d).mass b) := by
  apply (ht b).comp (f := fun ω : Field 2 => ω.comp (Reference.translate d))
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := info (Metric.closedBall (embed d) (1/2))
  refine Measurable.of_eval fun f => ?_
  have hs : tsupport ⇑(Reference.translate d f.val) ⊆ Metric.closedBall (embed d) (1/2) := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall,dist_eq_norm]
    by_contra hn
    exact hy (f.property (y - embed d) hn)
  exact Recovery.Strong.Magnetic.evaluate
    ((isCompact_closedBall ..).of_isClosed_subset (isClosed_tsupport _) hs) hs

variable {W : Reader (A × Tag.Bits)} {a : Signal.Mark}

theorem read_measurable (ht : Tight W) (hs : 2 ≤ scale m g a) :
    Measurable[info (within (center a) (scale m g a))] (read W a) := by
  have he : Metric.closedBall (embed a.1) (1/2) ⊆ within (center a) (scale m g a) := by
    intro y hy
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    change Critical.Interaction.radius (y-embed a.1) ≤ _
    exact (Collision.Ring.radius_le_two_norm _).trans (by linarith only [hs,hy])
  let _ : MeasurableSpace (Field 2) := info (within (center a) (scale m g a))
  exact Finset.measurable_sum _ fun b _ =>
    ((cell_mass ht a.1 b).mono (Recovery.Strong.Magnetic.info_mono he) le_rfl).mul measurable_const

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
