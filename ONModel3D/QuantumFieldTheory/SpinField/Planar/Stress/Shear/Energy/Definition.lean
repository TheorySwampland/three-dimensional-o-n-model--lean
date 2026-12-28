module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Radial energy data

The translation Gram inequality retains the angular deficit `L`.
No continuity or derivative of that deficit is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear

open Filter
open scoped Topology

structure EnergyData (N H L N' H' : ℝ → ℝ) (Δ C : ℝ) : Prop where
  lower : 1 / 2 < Δ
  constant : 0 ≤ C
  atRadius : ∀ r : ℝ, 0 < r → r ≤ 1 / 4 →
    0 ≤ N r ∧ 0 ≤ H r ∧ H r ≤ C * r ^ (4 * Δ) ∧ 0 ≤ H' r ∧ 0 ≤ L r ∧
    HasDerivAt N (N' r) r ∧ HasDerivAt H (H' r) r ∧
    (1 - 10 * r ^ 4) * (3 * N r + L r) ≤
      (1 + 20 * r ^ 4) * (r / 2 * N' r) + 270 * r ^ 4 * (r / 2 * H' r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear
end
