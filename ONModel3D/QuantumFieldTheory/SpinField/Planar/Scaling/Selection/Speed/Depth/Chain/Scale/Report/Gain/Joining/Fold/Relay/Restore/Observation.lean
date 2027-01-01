module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Definition

/-! The integral of a single menu atom agrees exactly with the product of its localized readings at the physical center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore

set_option maxHeartbeats 1700000

open Critical Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Recovery.Letter (Sensor)
open QFTInfra.Foundation (Point radius)
open Network
open Network.Eliminate (sampleMesh)
open Network.Flow.Mark (Book)
open Stress.Insertion.Radial (Word)
open TreeJet.Replace (Frame localize)
open Layout (Readout level wall array batch mark point)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {hν : IsFreeBoundaryState betaChi ν}
    {m N j B n i L : ℕ} {p : Site} {R ρ τ r s : Spacing} {ε D η : ℝ}
    {A κ : Type} [Fintype A] {K : Channel (width m) A}
    {P : Sensor A 0 L} {b : Book κ} {F : Flow.Frame κ}
    {g : Readout A ℝ m N j ρ}
local notation "U" => Layout.domain m j
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p
local notation "l" => Layout.diameter ρ (Flow.Mark.Book.unit b) v * width L

variable {w : Word} {x : Fin w.length → Point 2} {E : Set Site}

theorem observation_eq
    (a : TreeJet.Entry.Family K j (TreeJet.Entry.cost N j) (Layout.domain m j) E
      (array m N j p ρ τ r w x))
    (P : Sensor A 0 L) (s : Spacing) (g : Readout A ℝ m N j ρ) :
    observation a P g = Meet.Marker.word univ (localize (points s x) (read a P s g)) := by
  funext σ
  rw [observation,TreeJet.Kernel.shifted,Function.comp_apply]
  unfold batch
  rw [TreeJet.Entry.Family.value P a (fun k => g (mark p τ r (x k) (w.label k))),Finset.prod_apply]
  refine prod_congr rfl fun k _ => ?_
  unfold localize TreeJet.Replace.relocate read TreeJet.Kernel.shifted
  simp only [Function.comp_apply]
  apply congrArg ((TreeJet.Entry.sample K _ (a.item k).within).value P (g (mark p τ r (x k) (w.label k))))
  funext z
  simp only [StatisticalMechanics.shift]
  exact congrArg σ (by abel)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
