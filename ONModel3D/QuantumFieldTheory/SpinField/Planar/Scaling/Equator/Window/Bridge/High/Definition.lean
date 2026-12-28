module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Precision

/-! Uniform posterior moments for a matched Gaussian table at fixed
total precision per site. The constant is independent of the exact
exterior pins and of the size of the graph. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Capacity
open NonGaussian (boxSum)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord)

def Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (M : ℝ) (p : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ {Λ : Finset Site} {I : Type} [Fintype I] {R : ℕ}
    (A : Channel ↥Λ I) (D : Finset ↥Λ) (ξ : Pattern 2 Λ) {x : ↥Λ},
      move x.val (box (R+1)) ⊆ Λ →
      (∀ y ∈ D, y.val ∉ move x.val (box R)) →
      (∀ k, 0 ≤ A.amp k) →
      (∀ z, A.price z ≤ 4*M / boxSum ν R) →
      ∀ i : Fin 2, Window.Prediction.moment (hidden (freeGraph betaChi_pos.le Λ) D ξ).toMeasure
        (A.input D ξ) (fun η => coord i x (splice D η ξ)) (2*p) ≤
        K * (boxSum ν R / ((R:ℝ)+1)^3)^p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.High
