module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Definition

/-! Compact magnetic reports along rows with varying laws,
mesh widths and magnetic units. Tolerances and finite lists of tests
are fixed before the row index and the bounded observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Critical Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report
open White.Predict (Coord vector)
open Gap.Report (Test)
open Planar.Recovery (location)
open Planar.Recovery.Block (Inside)
open Planar.Recovery.Block.Prediction (Sample)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

def Noisy (ν : ℕ → ProbabilityMeasure Ω) (D : Set (Point 2)) (a : ℕ → Spacing)
    (A : ℕ → Set Site) (Tests : ℕ → (Ω → ℝ) → Prop) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (U : Set (Point 2)) (M : ℝ),
    IsCompact U ∧ U ⊆ D ∧ 0 < M ∧ ∀ᶠ i : ℕ in atTop,
      ∃ Y : Ramp.Panel, (Y.support : Set Site) ⊆ location (a i) ⁻¹' U ∧
        (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M) ∧
        ∀ F : Ω → ℝ, Tests i F →
          ∃ (Z : Ω → ℝ) (q : Gaussian.Table (Coord Y) → ℝ),
            Test Z 1 ∧ Planar.Recovery.Prediction.Represents (ν i) (A i) F Z ∧ Test q 1 ∧
            (∫ σ, |Z σ - Gaussian.smooth q (vector (Planar.Recovery.Panel.mass (ν i) (a i)) Y σ)|
              ∂(ν i).toMeasure) ≤ d

def Approximation (ν : ℕ → ProbabilityMeasure Ω) (D : Set (Point 2)) (z a : ℕ → Spacing)
    (A : ℕ → Set Site) (Tests : ℕ → (Ω → ℝ) → Prop) : Prop :=
  ∀ d : ℝ, 0 < d →
    ∃ (U : Set (Point 2)) (m : ℕ) (C : ℝ) (noise : ProbabilityMeasure ℝ),
      IsCompact U ∧ U ⊆ D ∧ 0 < C ∧ noise.toMeasure ≪ volume ∧ ∀ᶠ i : ℕ in atTop,
      ∀ Y : Ω → ℝ, Tests i Y →
        ∃ (Z : Ω → ℝ) (W : Sample U (a i) (z i) C m) (q : (Fin m → ℝ) → ℝ),
          Test Z 1 ∧ Planar.Recovery.Prediction.Represents (ν i) (A i) Y Z ∧
          Test q 1 ∧ (∫ σ, |Z σ - W.value noise q σ| ∂(ν i).toMeasure) ≤ d

def Net (D : Set (Point 2)) (ν : ℕ → ProbabilityMeasure Ω)
    (S : LatticeFamily) (z a : ℕ → Spacing) : Prop :=
  ∀ U : Set (Point 2), IsCompact U → U ⊆ D → ∀ C d : ℝ, 0 < C → 0 < d →
    ∃ I : Finset (SpinTest 2), (∀ f ∈ I, Inside D f) ∧
      ∀ᶠ i : ℕ in atTop, ∀ V : Finset Site, (↑V : Set Site) ⊆ location (a i) ⁻¹' U →
        ∀ w : Site → ℝ, (∀ x ∈ V, |w x| ≤ C * (a i).val ^ 3 * (z i).val) →
          ∀ k : Fin 2, ∃ f ∈ I,
            (∫ σ, |(∑ x ∈ V, w x * (σ x).val k) -
              ((z i).val • S (a i) σ) f| ∂(ν i).toMeasure) ≤ d

structure Cylinder (D : Set (Point 2)) where
  count : ℕ
  test : Fin count → SpinTest 2
  inside : ∀ j, Inside D (test j)
  read : C((Fin count → ℝ), ℝ)
  bound : ∀ x, |read x| ≤ 1

def Cylinder.value {D : Set (Point 2)} (c : Cylinder D) (ω : Field 2) : ℝ :=
  c.read (fun j => ω (c.test j))

def Finite (D : Set (Point 2)) (ν : ℕ → ProbabilityMeasure Ω)
    (S : LatticeFamily) (z a : ℕ → Spacing)
    (A : ℕ → Set Site) (Tests : ℕ → (Ω → ℝ) → Prop) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (m : ℕ) (Y : Fin m → Cylinder D), ∀ᶠ i in atTop,
    ∀ F : Ω → ℝ, Tests i F →
      ∃ (Z : Ω → ℝ) (j : Fin m),
        Test Z 1 ∧ Planar.Recovery.Prediction.Represents (ν i) (A i) F Z ∧
        (∫ σ, |Z σ - (Y j).value ((z i).val • S (a i) σ)| ∂(ν i).toMeasure) ≤ d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
