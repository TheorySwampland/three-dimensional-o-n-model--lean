module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Dilation

/-!
# Magnetic words at the two ends of a chain of annuli

The row comes from the inverted word at fixed outer radius. The column
uses its own magnetic normalization at the smaller radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open scoped Topology

open Insertion.Radial

/-- Point correlation with the magnetic unit of each endpoint. -/
def pairing (K : Kernel 2) (Δ : ℝ) (n : ℕ) (x y : Word) : ℝ :=
  energy Δ y.length ((1 / 256 : ℝ) ^ n) *
    K (x.length + y.length) (Fin.append x.label y.label)
      (Fin.append ((256 : ℝ) • x.outer) (((1 / 256 : ℝ) ^ n) • y.point))

/-- Only the exponential rate is uniform in the endpoint words. -/
def Estimate (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (x y : Fin k → Word),
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      |(Matrix.of fun i j => pairing K Δ n (x i) (y j)).det| ≤
        D * (C ^ k / Real.sqrt (k.factorial : ℝ)) ^ n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Endpoint
end
