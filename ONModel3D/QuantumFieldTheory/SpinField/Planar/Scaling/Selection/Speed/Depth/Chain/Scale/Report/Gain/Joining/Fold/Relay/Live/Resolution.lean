module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Compare
import Mathlib.Tactic.Linarith

/-! Keep the same sites for the two template words while replacing each surrogate by its measured child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live

open Critical MeasureTheory NonGaussian Reference Filter Finset
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open TreeJet (Kernel Model)
open TreeJet.Entry (sample)
open TreeJet.Layout (sensor)
open Layout (Readout level wall mark point)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {A κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ε D β η C δ H c Z : ℝ} {m N j B n i L l : ℕ} {p x : Site} {R ρ r : Spacing}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {g g₁ g₀ : Readout A ℝ m N j ρ}
    {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n} {hp : ‖p‖ ≤ width m}
local notation "U" => Layout.domain m j
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p
local notation "d" => Layout.smallWall L ρ (Flow.Mark.Book.unit b) v

open Restore (Resolved front_mem rear_mem)
open Restore.Terminal (Close)

set_option maxHeartbeats 1400000

theorem resolved (hm : TreeJet.Measured P ν Q) (hr : Resolved hν h hi P g Z δ)
    (hc : Close h hi P Q g₁ g C η) (hL : (B:ℝ)^n ≤ R.val*width L)
    (hc' : C ≤ D) (hz : Z ≤ D) (he : δ+η ≤ H) :
    Resolved hν h hi P g₁ D H := by
  refine ⟨fun a o => (hc.cap a o).trans hc',hr.small,hr.covered,hr.inside,hr.outside,?_,?_⟩
  · intro z w
    refine ⟨fun k => ?_,(hr.front z w).apart⟩
    have hx : radius (w.val.val.point k) ≤ 4 :=
      ((w.val.property k).2.le.trans h.small).trans (by linarith only [(h.plan.zone i hi).small])
    exact improve hν hm (hc.leg hx (front_mem b z w k) (w.val.val.label k))
      ((hr.front z w).leg k)
      (h.plan.leg_housed hi hL h.interior P hx (g₁
        (mark p b.unit v (w.val.val.point k) (w.val.val.label k)))) hc' hz he
  intro z w
  refine ⟨fun k => ?_,(hr.rear z w).apart⟩
  have hx : radius (w.val.val.outer k) ≤ 4 := (Flow.Pattern.inverted_high w.val k).2.le
  exact improve hν hm (hc.leg hx (rear_mem b z w k) (w.val.val.label k))
    ((hr.rear z w).leg k)
    (h.plan.leg_housed hi hL h.interior P hx (g₁
      (mark p b.unit v (w.val.val.outer k) (w.val.val.label k)))) hc' hz he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Live
end
