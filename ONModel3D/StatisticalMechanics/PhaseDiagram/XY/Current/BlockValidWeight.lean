module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlockValid
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.BlockSplitWeight
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Defs

/-! The exterior validity indicator and all exterior weight factors are
constant on each fibre of the split. No assumption that this fibre has
positive mass is needed. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

namespace Placement

open scoped Classical

variable {Λ U V S : Finset Site} {n : ℕ} (P : Placement Λ U V n) (hS : S ⊆ V)
    (hV : neighborhood S ⊆ V) (h : incidentBonds U ⊆ internalBonds Λ)

theorem regionWeight_split_symm (β : ℝ) (u : P.Outer hS) (b : Fin n → Region S S) :
    regionWeight β h ((P.split hS).symm (u,b)) =
      (if P.OuterValid hS h u then P.outerWeight hS β u else 0) *
        ∏ i, localWeight β (P.interface hS hV i u) (b i) := by
  simp only [regionWeight,localWeight,P.regionValid_split_symm hS hV h,
    P.split_weight_symm hS β,Fintype.prod_ite_zero,ite_zero_mul_ite_zero]
  split <;> rfl

theorem regionWeight_factor (β : ℝ) :
    ∀ u : P.Outer hS, ∃ a : ℝ, ∀ b : Fin n → Region S S,
      regionWeight β h ((P.split hS).symm (u,b)) =
        a * ∏ i, localWeight β (P.interface hS hV i u) (b i) :=
  fun u => ⟨if P.OuterValid hS h u then P.outerWeight hS β u else 0,
    P.regionWeight_split_symm hS hV h β u⟩

end Placement

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
