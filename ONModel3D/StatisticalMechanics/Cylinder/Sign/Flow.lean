module

public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Equation
import Mathlib.Tactic

/-! Rotation identities for the first moments and paired paths in a field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign

open MeasureTheory PhaseDiagram
open FixedCenter.Large
open scoped Topology InnerProductSpace

variable {I T : Type} {N : ℕ+}

open FixedCenter.Large.Sign (Flow flow_of_climb)

variable [Fintype I] [DecidableEq I] {A : I → I → ℝ} {c : I → ℝ}
variable {a : Fin N} {V : Projection.Poly I N}

theorem first_flow (hs : ∀ i j, A i j = A j i) (hV : V ∈ Projection.visible I a a) (i : I) :
    Flow a V i (first A c i) (fun x => (∑ j, A i j * first A c j x) + c i * mass A c x) := by
  refine flow_of_climb hV i (continuous_first i) ?_ (fun x _ => ?_)
  · exact (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_first j)).add
      (continuous_const.mul continuous_mass)
  rw [first_eq hs]
  simp only [Wick.sweep, add_comm]

theorem entry_flow (hs : ∀ i j, A i j = A j i) (hV : V ∈ Projection.visible I a a) (i j : I) :
    Flow a V i (entry A c i j) (fun x => (∑ k, A i k * entry A c k j x) + c i * first A c j x) := by
  refine flow_of_climb hV i (continuous_entry i j) ?_ (fun x _ => ?_)
  · exact (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_entry k j)).add
      (continuous_const.mul (continuous_first j))
  rw [entry_eq hs]
  simp only [Wick.sweep, add_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign
end
