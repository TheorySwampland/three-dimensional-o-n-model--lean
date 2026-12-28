module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Twist
public import ONModel3D.QuantumFieldTheory.Infrastructure.Lattice.MaximalCorrelation.Definition
public import Mathlib.Logic.Function.DependsOn

/-!
# Magnetic recovery in one reflected cube

Each bit compares a real magnetic reading with a threshold. The same
list of tests is used in the limiting field and at every mesh. A row of
length j means all the bits in the first j positions.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- The first coordinate is normal to the reflecting plane. -/
def cube : Set (Point 2) :=
  {x | -3 < x 0 ∧ x 0 < -1 ∧ |x 1| < 1 ∧ |x 2| < 1}

/-- Coordinates of a lattice site at physical spacing a. -/
def location (a : Spacing) (x : Site) : Point 2 :=
  fun i => a.val * x i

/-- A smooth test with compact support inside the reference cube. -/
def Inside (f : SpinTest 2) : Prop :=
  HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ cube

/-- One threshold in the magnetic record. -/
structure Cut where
  /-- A two-component magnetic test. -/
  test : SpinTest 2
  /-- An atom-free cut in the limiting real reading. -/
  level : ℝ

/-- The sequence of bits observed in a field. -/
def bits (b : ℕ → Cut) (ω : Field 2) (i : ℕ) : Bool :=
  decide (ω (b i).test < (b i).level)

/-- The limiting bits generate all magnetic readings in the cube, up to
null sets. None of the cuts passes through an atom. -/
def Generates (μ : FieldLaw 2) (b : ℕ → Cut) : Prop :=
  (∀ i, Inside (b i).test ∧
    μ.toMeasure {ω | ω (b i).test = (b i).level} = 0) ∧
  ∀ f, Inside f → ∃ g : (ℕ → Bool) → ℝ, Measurable g ∧
    ∀ᵐ ω ∂μ.toMeasure, g (bits b ω) = ω f

/-- The part of a bounded local reading left over after conditioning on
the first j bits. A null cell has conditional mean zero. -/
def residual (ν : ProbabilityMeasure (SpinConfiguration 2))
    (b : ℕ → Cut) (j : ℕ) (F : SpinConfiguration 2 → Field 2)
    (X : SpinConfiguration 2 → ℝ) (σ : SpinConfiguration 2) : ℝ :=
  let cell := {τ | ∀ i : Fin j, bits b (F τ) i.val = bits b (F σ) i.val}
  X σ - (∫ τ in cell, X τ ∂ν.toMeasure) / ν.toMeasure.real cell

/-- First refine the mesh, then increase the number of bins. The bound
is uniform in the choice of the local reading at each mesh. -/
def CubeRecovery (ν : ProbabilityMeasure (SpinConfiguration 2))
    (S : LatticeFamily) (z : Spacing → Spacing) (μ : FieldLaw 2) : Prop :=
  ∃ b : ℕ → Cut, Generates μ b ∧ ∀ ε : ℝ, 0 < ε →
    ∀ᶠ j : ℕ in atTop, ∀ᶠ a : Spacing in atBot,
      ∀ X : SpinConfiguration 2 → ℝ,
        Measurable X → DependsOn X (location a ⁻¹' cube) →
        (∀ σ, X σ ∈ Set.Icc (0 : ℝ) 1) →
        let Y := residual ν b j (fun σ => (z a).val • S a σ) X
        |∫ σ, Y (σ ∘ QFTInfra.Lattice.MaximalCorrelation.axisReflection 0 0) * Y σ
          ∂ν.toMeasure| < ε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery
end
