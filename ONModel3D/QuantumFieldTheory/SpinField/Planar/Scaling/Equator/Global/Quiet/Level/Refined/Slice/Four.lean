module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Select.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Height

/-! The entropy defect of separated changes is the difference of two finite conditional charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice

open Set Metric Filter MeasureTheory
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra
open Loop.Ratio (radius)
open Latitude (widths belt)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def arm (M : Set ℂ → VonNeumannAlgebra H) (x : H) (A B : Set ℂ) :=
  chargeAt x (M (A ∩ B)) (M A) (M (B \ closure A))

structure Four (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (z : ℝ × ℝ)
    (A B : Set ℂ) : Prop where
  actual : arm (Table.net G z) x A B ≠ ⊤
  vacuum : arm (Table.net G z) G.vacuum A B ≠ ⊤
  eq : Bow.defect (entropy G x t z) A B =
    (arm (Table.net G z) x A B).toReal - (arm (Table.net G z) G.vacuum A B).toReal

structure Moving (I : Set ℝ) (X : ℝ → Set ℂ) : Prop where
  opened : ∀ r ∈ I, IsOpen (X r)
  small : ∀ r ∈ I, X r ⊆ ball 0 2
  nested : ∀ r ∈ I, ∀ s ∈ I, r < s → closure (X r) ⊆ X s

def Readable (κ s : ℝ) (A B : Set ℂ) :=
  Cap.Select.Aligned κ s A ∧ Cap.Select.Aligned κ s B ∧ Cap.Select.Aligned κ s (A ∩ B) ∧ Cap.Select.Aligned κ s (A ∪ B)

def Separated (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) : Prop :=
  ∀ θ ∈ belt, ∀ I ⊆ widths, ∀ X Y, Moving I X → Moving I Y →
    (∀ r ∈ I, ∃ d : ℝ, 0 < d ∧ Cell.gap (X r) (Y r) d) →
    (∀ r ∈ I, Readable (radius (θ,r)) (t (θ,r)) (X r) (Y r)) →
    ∀ᵐ r : ℝ, r ∈ I → Four G x t (θ,r) (X r) (Y r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice
