module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Diagonal
import Mathlib.Tactic

/-! Summing the two real coordinates gives the radial Laplacian and
the radial divergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream
open Leaf (Side partialD secondD)

variable {N : ℕ+} {V E : Type} (G : Graph N V E) (q : Base N V E)
    {s : ℝ} {x : Space E} {i : Side E}

theorem norm_unit (hp : 0 < G.T q s x true i) :
    ‖unit G q s x i‖ = 1 := by
  rw [unit, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
  exact div_self hp.ne'

theorem square_parts (hp : 0 < G.T q s x true i) :
    (part (unit G q s x i) 0)^2 + (part (unit G q s x i) 1)^2 = 1 := by
  have ht := Complex.sq_norm_sub_sq_re (unit G q s x i)
  rw [norm_unit G q hp] at ht
  simp only [part, ↓reduceIte, Fin.isValue, one_ne_zero]
  linarith

private theorem pair (r F d a b : ℝ) (h : a^2 + b^2 = 1) :
    (1 - a^2) / r * F + a^2 * d + ((1 - b^2) / r * F + b^2 * d) = d + F / r := by
  rw [show b^2 = 1 - a^2 by linarith only [h]]
  ring

variable [Fintype E]

theorem sum_index (f : Index E → ℝ) :
    ∑ j, f j = ∑ i, (f (axis i 0) + f (axis i 1) +
      (f ((i,false),0) + f ((i,false),1))) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Fin.sum_univ_two, axis]

variable [Fintype V] [DecidableEq V] [DecidableEq E]
    (t : E → ℝ) (hs : 0 < s) (hT : Leaf.Pos (G.T q s x true))

include hs hT

theorem laplacian :
    let T := G.T q s x true
    (∑ j, Ito.hess (pressure G t q) s x j j) =
      ∑ i, (secondD (angular G t q s) T i + partialD (angular G t q s) T i / T i) := by
  intro T
  rw [sum_index]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hessian_true G t q hs hT, hessian_true G t q hs hT,
    hessian_false G t q hs hT, hessian_false G t q hs hT, add_zero, add_zero]
  exact pair _ _ _ _ _ (square_parts G q (hT i))

theorem divergence :
    let T := G.T q s x true
    (∑ j, Ito.jac (backward G t q) s x j j) =
      ∑ i, (partialD (velocity G t q s i) T i + velocity G t q s i T / T i) := by
  intro T
  rw [sum_index]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [jacobian_true G t q hs hT, jacobian_true G t q hs hT,
    jacobian_false G t q hs hT, jacobian_false G t q hs hT, add_zero, add_zero]
  exact pair _ _ _ _ _ (square_parts G q (hT i))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
