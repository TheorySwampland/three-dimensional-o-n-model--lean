module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Symmetric
import Mathlib.Tactic

/-! The even parts of all powers preserve both subspaces.
Their odd parts interchange the two subspaces. These are the
two block identities needed to reverse the orthogonal map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E ≃ₗᵢ[ℝ] E} {S : Submodule ℝ E} {x y : E}

theorem power_apply (u : E ≃ₗᵢ[ℝ] E) (m n : ℤ) (x : E) :
    (u ^ m) ((u ^ n) x) = (u ^ (m+n)) x := by
  rw [zpow_add]
  rfl

theorem power_flip (u : E ≃ₗᵢ[ℝ] E) (m : ℤ) (x y : E) :
    ⟪(u ^ m) x, y⟫_ℝ = ⟪x, (u ^ (-m)) y⟫_ℝ := by
  rw [zpow_neg]
  exact (u ^ m).inner_map_eq_flip x y

theorem pair_neg (h : Pairs u x y) (n : ℤ) :
    ⟪x, (u ^ (-n)) y⟫_ℝ = ⟪x, (u ^ n) y⟫_ℝ :=
  (power_flip u n x y).symm.trans (h n)

namespace Complete

theorem even (h : Complete u S) (hx : x ∈ S) (n : ℤ) :
    (u ^ n) x + (u ^ (-n)) x ∈ S := by
  refine (h _).mpr fun y hy m => ?_
  have hs := (h x).mp hx y hy
  rw [map_add, inner_add_left, inner_add_left, power_apply, power_apply,
    hs (m+n), hs (m + -n), power_flip u n, power_flip u (-n), power_apply,
    power_apply, neg_neg, add_comm (-n) m, add_comm n m, add_comm]

theorem odd (h : Complete u S) (hx : x ∈ S) (n : ℤ) :
    (u ^ n) x - (u ^ (-n)) x ∈ Sᗮ := by
  refine (S.mem_orthogonal' _).mpr fun y hy => ?_
  rw [inner_sub_left, (h x).mp hx y hy n, power_flip u (-n), neg_neg, sub_self]

theorem even_perp (h : Complete u S) (hx : x ∈ Sᗮ) (n : ℤ) :
    (u ^ n) x + (u ^ (-n)) x ∈ Sᗮ := by
  refine (S.mem_orthogonal' _).mpr fun y hy => ?_
  rw [inner_add_left, power_flip, power_flip u (-n), neg_neg, add_comm,
    ← inner_add_right]
  exact (S.mem_orthogonal' _).mp hx _ (h.even hy n)

theorem perp_neg (h : Complete u S) (hx : x ∈ Sᗮ) (hy : y ∈ S) (n : ℤ) :
    ⟪x, (u ^ (-n)) y⟫_ℝ = -⟪x, (u ^ n) y⟫_ℝ := by
  have he := (S.mem_orthogonal' _).mp hx _ (h.even hy n)
  rw [inner_add_right, add_comm] at he
  exact eq_neg_of_add_eq_zero_left he

theorem odd_perp (h : Complete u S) (hx : x ∈ Sᗮ) (n : ℤ) :
    (u ^ n) x - (u ^ (-n)) x ∈ S := by
  refine (h _).mpr fun y hy m => ?_
  rw [map_sub, inner_sub_left, inner_sub_left, power_apply, power_apply, power_flip,
    power_flip u (m + -n), h.perp_neg hx hy, h.perp_neg hx hy,
    power_flip u n, power_flip u (-n), power_apply, power_apply, neg_neg,
    add_comm (-n) m, add_comm n m, neg_sub_neg]

end Complete

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
