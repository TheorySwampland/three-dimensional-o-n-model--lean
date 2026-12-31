module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Region
import Mathlib.Tactic.Linarith

/-! Regroup all children as a single private input word. Its translated
reader is tight at the mother scale and agrees with the fine cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical NonGaussian Filter MeasureTheory Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (child)
open Recovery.Letter (Word)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D commute)
open UniqueCFT.Report (Law)
open Equator.Rigid (normalizedLaw)
open Meet.Restart (Tight)
open scoped Classical Topology

namespace Reading

variable {A : Type} [Fintype A] {Q : FieldLaw 2} {Δ : ℝ} {W : Reader A} {m : ℕ}

def groupedReader (W : Reader A) (Δ : ℝ) (m : ℕ) : Reader (Word A m) where
  law ω := Law.array (fun d : ↥(box m) => W.sensor.read (D Δ m ω) d.val)
  measurable y := Finset.measurable_fun_prod _ fun d _ =>
    (W.sensor.measurable d.val (y d)).comp (Selection.Letter.Packet.Sensor.measurable Δ m)

theorem grouped_tight (h : Tight W) (Δ : ℝ) (m : ℕ) : Tight (groupedReader W Δ m) := by
  intro y
  refine Finset.measurable_fun_prod _ fun d _ => ?_
  refine Selection.Letter.Packet.Field.placed h Δ d.val ?_ (y d)
  have hd := Critical.mem_box_norm.mp d.property
  unfold width
  push_cast
  linarith

theorem grouped_read (W : Reader A) (Δ : ℝ) (m : ℕ) (ω : Field 2) (z : Site) :
    (groupedReader W Δ m).sensor.read ω z =
      Law.array (fun d => W.sensor.read (D Δ m ω) (child m z d)) := by
  simp only [groupedReader,Reader.sensor,commute,child,Reference.translate_add]
  rfl

theorem euclidean {R : Reference.Sensor (Field 2) (Word A m)} {n : ℕ}
    (h : ∀ z ∈ box n, ∀ ω, R.read ω z = (groupedReader W Δ m).sensor.read ω z) :
    Euclidean R (shrink Δ m) W n := by
  intro z hz ω
  rw [h z hz,grouped_read,restore]

end Reading

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
