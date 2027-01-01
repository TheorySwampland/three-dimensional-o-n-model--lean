module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Motion

/-! State the per-word comparison with the same observed menu on both sides of the insertion. -/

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

def source (hν : IsFreeBoundaryState betaChi ν) (τ s : Spacing) (w : Word) :
    Fin w.length → Observable :=
  fun k => TreeJet.Thick.origin hν (Identify.leg_mesh s τ) (w.label k)

def points (s : Spacing) {u : ℕ} (x : Fin u → Point 2) := Collision.cell s ∘ x

def template (hν : IsFreeBoundaryState betaChi ν) (τ s : Spacing) (w : Word)
    (x : Fin w.length → Point 2) :=
  Meet.Marker.word univ (localize (points s x) (source hν τ s w))

variable {w : Word} {x : Fin w.length → Point 2} {E : Set Site}

def read (a : TreeJet.Entry.Family K j (TreeJet.Entry.cost N j) (Layout.domain m j) E (array m N j p ρ τ r w x))
    (P : Sensor A 0 L) (s : Spacing) (g : Readout A ℝ m N j ρ)
    (k : Fin w.length) :=
  (TreeJet.Entry.sample K _ (a.item k).within).shifted P (center 0 L p + points s x k)
    (g (mark p τ r (x k) (w.label k)))

def observation (a : TreeJet.Entry.Family K j (TreeJet.Entry.cost N j) (Layout.domain m j) E
    (array m N j p ρ τ r w x))
    (P : Sensor A 0 L) (g : Readout A ℝ m N j ρ) :=
  a.read.shifted P (center 0 L p) (batch p τ r g w x)

structure Resolved (hν : IsFreeBoundaryState betaChi ν)
    (h : Layout.Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (P : Sensor A 0 L) (g : Readout A ℝ m N j ρ) (D η : ℝ) : Prop where
  cap : ∀ a y, |g a y| ≤ D
  small : 2 * (Layout.diameter ρ b.unit (Layout.level F.ratio r i) * width L) ≤ wall L B R r i
  covered : Cut.Lattice.Covered R b.left (wall L B R r i)
  inside : ∀ z, ∀ w : (b.inner z).support, ∀ k,
    StatisticalMechanics.move (points (sampleMesh R (wall L B R r i)) w.val.val.point k)
      (box (Layout.diameter ρ b.unit (Layout.level F.ratio r i)*width L)) ⊆ box (wall L B R r i-1)
  outside : ∀ z, ∀ w : (b.outer z).support, Thermal.Dose.Prediction.Clear
    (fun k : Option (Fin w.val.val.length) =>
      k.elim 0 (points (sampleMesh R (wall L B R r i)) w.val.val.outer))
    (fun k => k.elim (wall L B R r i)
      (fun _ => Layout.diameter ρ b.unit (Layout.level F.ratio r i)*width L)) univ
  front : ∀ z, ∀ w : (b.inner z).support,
    Frame ν (points (sampleMesh R (wall L B R r i)) w.val.val.point)
      (fun _ => Layout.diameter ρ b.unit (Layout.level F.ratio r i) * width L)
      (source hν b.unit (sampleMesh R (wall L B R r i)) w.val.val)
      (read (h.front hi z w) P (sampleMesh R (wall L B R r i)) g) D η
  rear : ∀ z, ∀ w : (b.outer z).support,
    Frame ν (points (sampleMesh R (wall L B R r i)) w.val.val.outer)
      (fun _ => Layout.diameter ρ b.unit (Layout.level F.ratio r i) * width L)
      (source hν b.unit (sampleMesh R (wall L B R r i)) w.val.val)
      (read (h.rear hi z w) P (sampleMesh R (wall L B R r i)) g) D η

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
