module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compression.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Setup

/-! Uniform white experiments at the panel radius. Each fixed enlargement
is allowed its own estimates. All constants precede the row index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Stress.Fixed.Construction.Displacement.Report
open White (Index signal)
open Planar.Recovery.Block.Compression (radius)
open Collision (State)

def Price (ν : ℕ → State) (a : ℕ → Spacing) : Prop :=
  ∀ K : ℕ, 0 < K → ∀ T : ℝ, 0 < T → ∃ p C : ℝ, 0 < p ∧ 1 ≤ C ∧
    ∀ᶠ i : ℕ in atTop, Gaussian.Moment (ν i).toMeasure (signal (ν i) T (radius K (a i))) p C

def Weak (ν : ℕ → State) (a : ℕ → Spacing) : Prop :=
  ∀ K : ℕ, 0 < K → ∀ T : ℝ, 0 < T → ∃ b D : ℝ, 0 < b ∧ b < 2 ∧ 0 ≤ D ∧
    ∀ᶠ i : ℕ in atTop, Gaussian.second (ν i).toMeasure (signal (ν i) (b*T) (radius K (a i))) ≤ D

def Rows (ν : ℕ → State) (a : ℕ → Spacing) : Prop :=
  ∀ K : ℕ, 0 < K → ∀ T : ℝ, 0 < T → ∃ D : ℝ, 0 < D ∧
    ∀ d : ℝ, 0 < d → ∃ n : ℕ, 0 < n ∧ ∀ᶠ l : ℕ in atTop,
      let r := radius K (a l)
      let R := Block.row (ν l).toMeasure (signal (ν l) T r) (signal (ν l) T r)
      (∀ i, (∑ j, R i j ^ 2) ≤ D / (r:ℝ)^3) ∧
      (∀ i k, i.2 = k.2 → i.1.val - k.1.val ∈ box (r/n) →
        (∑ j, (R i j - R k j)^2) ≤ d / (r:ℝ)^3)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Compression
end
