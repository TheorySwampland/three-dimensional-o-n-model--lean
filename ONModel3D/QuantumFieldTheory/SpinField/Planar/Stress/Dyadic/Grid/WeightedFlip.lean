module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.WeightedParity

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Definition

/-! # Reflection after averaging the weighted root -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open Mesh.Grid
open scoped ENNReal

variable {ν : Law}

/-- The same offset and orientation change works simultaneously for all
weights that have a definite parity under a reversal of positions. -/
theorem raw_reflect (hν : IsFreeBoundaryState betaChi ν)
    (W : Window) (H : Marks) (k : ℕ) (ℓ M K : ℝ)
    {V : Net.Public H → Weight (Net.Index k M)} {d : ℝ}
    (hw : ∀ᵐ ω ∂(Net.law H).toMeasure, Transforms
      (Net.table W ν H k ℓ M (Net.flip H ω)) M (Equiv.refl _) Posterior.parity
        d (V (Net.flip H ω)) (V ω)) (σ : SpinConfiguration 2) :
    raw ν ℓ M K (Net.law H) (Net.table W ν H k ℓ M) V (σ ∘ Neg.neg) =
      d * raw ν ℓ M K (Net.law H) (Net.table W ν H k ℓ M) V σ := by
  rw [raw, raw, mul_left_comm d, ← integral_const_mul d]
  congr 1
  conv_rhs => rw [← (Net.flip_preserving H).integral_comp']
  apply integral_congr_ae
  filter_upwards [hw, Net.flip_matches W ν H k ℓ M] with ω hω h'
  exact centered_reflect hν h' hω σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
