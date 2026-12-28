module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Result

/-! The two clipping budgets and the insertion estimate can be
taken with different powers and rates. Use the slower exponential and
the larger polynomial throughout one comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian Filter

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {b : Bool} {L M a D q E : ℝ}

theorem single_of_budget (hν : IsFreeBoundaryState betaChi ν) (hL : 1 ≤ L)
    (hM : N.depth b ≤ 4 * M) (hm : 1 ≤ M)
    (h : N.SingleBudget W ν b L E) (he : Real.sqrt E ≤ D * M ^ q * Real.exp (-(a * M))) :
    N.ClipSmall W ν b L a (2 * (clipCoefficient N.k W * D)) (q + 24) M := by
  apply N.clipSmall W hν b hL
  intro p
  have hp := clipCoefficient_pos W N.k
  have ht := zero_lt_one.trans_le hm
  refine (N.public_cost W hν p b hL h).trans
    ((N.singlePrice_le W hL h.choose hM).trans ?_)
  refine (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ clipCoefficient N.k W * M ^ 24)).trans_eq ?_
  rw [Real.rpow_add ht,Real.rpow_ofNat]
  ring

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
