module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Restricted
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Swap

/-! Conditioning a finite XY graph on the spins of `S`. The external
fields on the other sites point in arbitrary planar directions. Edges
internal to `S` are retained in both partitions, as required for the
cancellation in `continuity/predict-ward.md`, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction

open MeasureTheory StatisticalMechanics StatisticalMechanics.LayerBridge.Capacity
open scoped ENNReal InnerProductSpace

variable {I E : Type}

/-- One real component of the spin at a labeled vertex. -/
def coord (i : Fin 2) (a : I) (σ : I → Spin 2) : ℝ := (σ a).val i

variable [Fintype E] (g : Graph I E)

/-- The actual pair interaction at the current squared radii. -/
def density (q : I → ℝ) (σ : I → Spin 2) : ℝ :=
  Real.exp (∑ e, g.weaken q e * ⟪(σ (g.left e)).val,(σ (g.right e)).val⟫_ℝ)

variable [Fintype I] [DecidableEq I] (S : Finset I) (ξ : I → Spin 2)

/-- Fix the spins of `S` to `ξ` and integrate the complement. The extra
coordinates on `S` in the integration variable have probability mass one. -/
def fixedVacuum (q : I → ℝ) : ℝ :=
  ∫ η, density g q (splice S η ξ) ∂LeeYang.prior I 2

/-- Unnormalized conditional reading of a spin observable. -/
def fixedMoment (F : (I → Spin 2) → ℝ) : ℝ :=
  ∫ η, F (splice S η ξ) * density g 1 (splice S η ξ) ∂LeeYang.prior I 2

def fixedMean (F : (I → Spin 2) → ℝ) : ℝ :=
  fixedMoment g S ξ F / fixedVacuum g S ξ 1

/-- Conditional covariance of two real-coordinate readings, multiplied by
the partition function of the fixed boundary. -/
def covarianceMass (i : Fin 2) (a b : I) : ℝ :=
  fixedMoment g S ξ (fun σ => coord i a σ * coord i b σ) -
    fixedMean g S ξ (coord i a) * fixedMoment g S ξ (coord i b)

/-- The one-sided coordinate estimate needed from the mixed covariance
comparison of `embedding/association/probe-root.md`, (3). The right hand
side carries dot-product normalization and is unnormalized. -/
def PlaneBound : Prop :=
  ∀ (ζ : I → Spin 2) (i : Fin 2) (a b : I), a ∉ S → b ∉ S →
    ENNReal.ofReal (2 * covarianceMass g S ζ i a b) ≤
      restrictedMass g S (fixedVacuum g S ζ) a b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction
end
