module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Iteration

/-! The middle report is used only to simulate bounded tests of the
two noisy reports on its sides. No exact wall appears in this local
comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {β X M ε : ℝ} {ν : ProbabilityMeasure Ω} {Y L R : Ramp.Panel}
    {r : ℕ} {d : Ramp.Rate}

def output (X : ℝ) (L : Ramp.Panel) (F : Gaussian.Table (Coord L) → ℝ) (σ : Ω) :=
  Gaussian.smooth F (vector X L σ)

def ByPanel (ν : ProbabilityMeasure Ω) (X : ℝ) (Y R L : Ramp.Panel) (δ : ℝ) : Prop :=
  ∀ F : Gaussian.Table (Coord L) → ℝ, Test F 1 →
    ∃ q : Gaussian.Table (Coord Y) → ℝ, Test q 1 ∧ ∀ Z : Gaussian.Table (Coord R) → ℝ,
      Test Z 1 →
      |(∫ σ, output X R Z σ * output X L F σ ∂ν.toMeasure) -
        ∫ σ, output X R Z σ * output X Y q σ ∂ν.toMeasure| ≤ δ

def Both (ν : ProbabilityMeasure Ω) (X : ℝ) (Y : Ramp.Panel) (P Q : Finset Site)
    (δ : ℝ) : Prop :=
  Panel.Reads ν X Y P Q δ ∧ Panel.Reads ν X Y Q P δ

def Exchange (ν : ProbabilityMeasure Ω) (d : Ramp.Rate) (r : ℕ) : Prop :=
  ∀ (g : Ramp.Gap 0 r ∅) (n : ℕ), Ramp.Ready d r g.width (Ramp.ratio r n) →
    Ramp.ratio r n ^ (4*d.p) ≤ r → ∀ (L R : Ramp.Panel),
      L.Fits g.left.band (Ramp.ratio r n ^ (96*d.p)) →
      R.Fits g.right.band (Ramp.ratio r n ^ (96*d.p)) →
      ∃ Y : Ramp.Panel, Y.Fits g.middle (Ramp.ratio r n ^ d.p) ∧
        ByPanel ν (boxSum ν r) Y L R (d.limit (Ramp.ratio r n) / 8) ∧
        ByPanel ν (boxSum ν r) Y R L (d.limit (Ramp.ratio r n) / 8)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Screen
end
