module

public import ONModel3D.StatisticalMechanics.Susceptibility.Exit.Prefix

/-! Reindex the first-exit sum by the two orientations of each actual
edge. This also accounts for parallel edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit

open PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (g : Bridge.Graph V E) (W : Finset V)

theorem sum_jump (F : V → V → ℝ) :
    (∑ a, ∑ b, g.jump a b * F a b) = ∑ e, g.coupling e / 2 *
      (F (g.left e) (g.right e) + F (g.right e) (g.left e)) := by
  simp only [Sector.jump_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, XY.Current.Arrow, Fintype.sum_prod_type,
    Fintype.sum_bool]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [mul_add, add_comm]
  rfl

def crossing (x y a b : V) : ℝ :=
  if a ∈ W ∧ b ∉ W then response (inside g W) 1 x a * response g 1 b y else 0

theorem edge_bound {x y : V} (hx : x ∈ W) (hy : y ∉ W) :
    response g 1 x y ≤ ∑ e, g.coupling e / 2 *
      (crossing g W x y (g.left e) (g.right e) +
       crossing g W x y (g.right e) (g.left e)) := by
  rw [← sum_jump]
  refine (cut_response g W hx hy).trans_eq (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_)
  simp only [flux, crossing]
  split <;> ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit
end
