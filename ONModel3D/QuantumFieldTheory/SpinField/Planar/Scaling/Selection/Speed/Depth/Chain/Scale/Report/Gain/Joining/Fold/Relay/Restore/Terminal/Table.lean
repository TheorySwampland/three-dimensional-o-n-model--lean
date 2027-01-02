module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Cell

/-! Put both readings on the original mark-indexed space. On unused marks a zero extension and a uniform cutoff suffice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1800000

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
    {A κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A]
    {ε D β η C δ H c : ℝ} {m N j B n i L l : ℕ} {p x : Site} {R ρ r : Spacing}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f : Fin 2 → A → ℝ} {u₁ u₀ : Letters A}
    {g g₁ g₀ : Readout A ℝ m N j ρ}
    {h : Layout.Context K N j B n p R ρ F b ε r} {hi : i ≤ n} {hp : ‖p‖ ≤ width m}
local notation "U" => Layout.domain m j
local notation "v" => Layout.level (Flow.Frame.ratio F) r i
local notation "M" => wall L B R r i
local notation "T" => sampleMesh R M
local notation "α" => center 0 L p
local notation "d" => Layout.smallWall L ρ (Flow.Mark.Book.unit b) v

def trim (C : ℝ) (g : Readout A ℝ m N j ρ) : Readout A ℝ m N j ρ :=
  fun a => if ∀ o, |g a o| ≤ C then g a else 0

omit [MeasurableSpace A] in
theorem trim_cap (hC : 0 ≤ C) (g : Readout A ℝ m N j ρ) : ∀ a o, |trim C g a o| ≤ C := by
  intro a o
  unfold trim
  split
  · rename_i h
    exact h o
  simpa only [Pi.zero_apply,abs_zero]

def child (K : Channel (width m) A) (Q : Model (↥U → A)) (f : Fin 2 → A → ℝ)
    (u₁ : Letters A) (N : ℕ) (ρ : Spacing) : Readout A ℝ m N j ρ := fun a =>
  if e : TreeJet.Entry.support K (sensor m N ρ j a) ⊆ U then
    if hx : a.1 ∈ U then
      Q.average (sample K _ e) (Expense.pointKernel A ⟨a.1,hx⟩)
        (normalized f u₁ a.2.1 a.2.2)
    else 0
  else 0

def block (K : Channel (width m) A) (Q : Model (↥U → A)) (f : Fin 2 → A → ℝ)
    (u₀ : Letters A) (N : ℕ) (ρ : Spacing) (p : Site) (n : ℕ) :
    Readout A ℝ m N j ρ := fun a =>
  if e : TreeJet.Entry.support K (sensor m N ρ j a) ⊆ U then
    let y := Positive.coarse m p a.1
    if hx : TreeJet.Entry.support K (0,{y}) ⊆ U then
      Q.average (sample K _ e) (sample K _ hx) (onParent f u₀ n a.2.2 y)
    else 0
  else 0

variable {a : Signal.Mark}

theorem child_eq (e : TreeJet.Entry.support K (sensor m N ρ j a) ⊆ U)
    (hx : a.1 ∈ U)
    (hc : ∀ o, |Q.average (sample K _ e) (Expense.pointKernel A ⟨a.1,hx⟩)
      (normalized f u₁ a.2.1 a.2.2) o| ≤ C) :
    trim C (child K Q f u₁ N ρ) a = Q.average (sample K _ e)
      (Expense.pointKernel A ⟨a.1,hx⟩) (normalized f u₁ a.2.1 a.2.2) := by
  rw [trim]
  simp only [child,dite_eq_left e,dite_eq_left hx,ite_eq_left hc]

theorem block_eq (e : TreeJet.Entry.support K (sensor m N ρ j a) ⊆ U)
    (hx : TreeJet.Entry.support K (0,{x}) ⊆ U)
    (hp : Positive.coarse m p a.1 = x)
    (hc : ∀ o, |Q.average (sample K _ e) (sample K _ hx)
      (onParent f u₀ n a.2.2 x) o| ≤ C) :
    trim C (block K Q f u₀ N ρ p n) a = Q.average (sample K _ e) (sample K _ hx)
      (onParent f u₀ n a.2.2 x) := by
  subst x
  rw [trim]
  simp only [block,dite_eq_left e,dite_eq_left hx,ite_eq_left hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
