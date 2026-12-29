module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Definition

/-! # One annular report for two finite records

The finite reading table uses the susceptibility at four
times the ceiling of the inverse mesh. At that lattice radius
the two records leave a full factor of two for the noisy sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

def radius (a : Spacing) := 4 * ⌈a.val⁻¹⌉₊

def band (a : Spacing) := box (2 * radius a) \ box (radius a)

def mass (ν : ProbabilityMeasure Ω) (a : Spacing) := boxSum ν (radius a)

/-- The entropy deficit is measured in the actual noisy law. -/
def Rows (ν : ℕ → ProbabilityMeasure Ω) (a : ℕ → Spacing) (P Q : ℕ → Finset Site) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i : ℕ in atTop,
    ∃ Y : Ramp.Panel, Y.Fits (band (a i)) M ∧
      cmi (Ramp.White.H (ν i) (mass (ν i) (a i))) (Ramp.truth (P i)) Y.read
        (Ramp.truth (Q i)) ≤ ε

def Reads (ν : ProbabilityMeasure Ω) (X : ℝ) (Y : Ramp.Panel) (A B : Finset Site) (d : ℝ) :
    Prop :=
  ∀ F : Ω → ℝ, Test F 1 → DependsOn F (B : Set Site) →
    ∃ q : Gaussian.Table (Coord Y) → ℝ, Test q 1 ∧ ∀ Z : Ω → ℝ, Test Z 1 →
      DependsOn Z (A : Set Site) →
      |(∫ σ, Z σ * F σ ∂ν.toMeasure) -
        ∫ σ, Z σ * Gaussian.smooth q (vector X Y σ) ∂ν.toMeasure| ≤ d

def Noisy (ν : ℕ → ProbabilityMeasure Ω) (a : ℕ → Spacing) (A B : ℕ → Finset Site) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ M : ℝ, 0 < M ∧ ∀ᶠ i : ℕ in atTop,
    ∃ Y : Ramp.Panel, (Y.support : Set Site) ⊆
        Planar.Recovery.location (a i) ⁻¹' {x : Point 2 | 3 ≤ ‖x‖ ∧ ‖x‖ ≤ 9} ∧
      (∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 M) ∧
      Reads (ν i) (mass (ν i) (a i)) Y (A i) (B i) d ∧
      Reads (ν i) (mass (ν i) (a i)) Y (B i) (A i) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel
end
