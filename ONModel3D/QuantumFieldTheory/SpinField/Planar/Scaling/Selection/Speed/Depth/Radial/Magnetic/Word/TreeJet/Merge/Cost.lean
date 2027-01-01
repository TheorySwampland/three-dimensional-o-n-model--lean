module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Merge.House
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the same universal coefficient at the child and root steps.
Extend a function on the current family by zero on unused branches. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Finset WordJet PowerSeries
open scoped Classical

open Critical Network NonGaussian MeasureTheory Stress.Fixed Reference
open Network.Diagram (Branch Chain)
open Magnetic.Word.Geometry (scene)
open Recovery.Letter (Sensor)
open Chain.Scale.Report.Gain.Carrier (reader)
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Network.Flow.Mark (Book)
open StatisticalMechanics (shift move)
open Meet.Reading

local notation "Ω" => SpinConfiguration 2
variable {A κ : Type} [Fintype A] {L m N j B : ℕ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {t : F.Tone} {b : Book κ}
    {R ρ : Spacing} {T ε : ℝ} {ν : ProbabilityMeasure Ω}
    {i : Chain (Contact.form t)} {v : Branch (Contact.form t)}
    (h : Entry.Context K N R ρ b t j ε)
    (P : Sensor A 0 L)
    (hf : Tree.Fits R T F.protect B (scene t)) (hF : F.ratio.val = (B:ℝ))
    (he : (spacing T).val * width L = (Signal.step F j).val)
local notation "S₀" => box (Survey.extentBox m j)
local notation "e₀" => Tree.entry R T B (scene t)
local notation "r₀" => Tree.exitAt R T B (scene t)
local notation "y₀" => Tree.anchor T (scene t)
local notation "z₀" => Target.origin T B (scene t)
local notation "U₀" => Entry.terminal m N R ρ b t j

namespace Merge

def Cost (C : ℝ) := ∀ {s : Diagram.Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Diagram.Data s}
    (h : Tree.Fits R T A B x) (X : Tree.Family R T B x),
    (∀ i, prediction (Tree.merge h i X).val (Tree.entry R T B x i) ≤
      C^(Tree.kids A B x i).card * ∏ v ∈ Tree.kids A B x i, Tree.cost X v) ∧
    ∀ {ν : Collision.State}, IsFreeBoundaryState betaChi ν →
      |Tree.expectation ν A X| ≤ C^(Tree.roots A B x).card * ∏ v ∈ Tree.roots A B x, Tree.cost X v

theorem cost : ∃ C ≥ (1:ℝ), Cost C := Tree.merge_cost

end Merge

namespace Entry.Context

variable {p : Option (Branch (Contact.form t))}

def extend (f : ∀ v : ↥(group t p), Output A (U₀ v) → ℝ) (v : Branch (Contact.form t)) :
    Output A (U₀ v) → ℝ :=
  if hv : v ∈ group t p then f ⟨v,hv⟩ else 0

omit [Fintype A] in
theorem extend_apply (f : ∀ v : ↥(group t p), Output A (U₀ v) → ℝ)
    (v : ↥(group t p)) : extend f v.val = f v := by
  rw [extend,dite_eq_left v.property]

def familyAt (hf : Tree.Fits R T F.protect B (scene t)) (hF : F.ratio.val = (B:ℝ))
    (he : (spacing T).val * width L = (Signal.step F j).val)
    (f : ∀ v : ↥(group t p), Output A (U₀ v) → ℝ) : Tree.Family R T B (scene t) :=
  fun v => ⟨(h.lastKernel v).shifted P (y₀ v-z₀) (extend f v),
    (h.lastKernel v).shifted_bounded P _ _,h.housed P hf hF he v _⟩

include hF in
theorem children_eq (p : Option (Branch (Contact.form t))) :
    Diagram.Forest.children F.protect B (scene t) univ p = group t p := by
  rw [← hF]

end Entry.Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
