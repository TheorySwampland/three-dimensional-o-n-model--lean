module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Power
import Mathlib.Tactic

/-! Reflection across the maximal fixed subspace conjugates the
given isometry to its inverse and fixes the prescribed vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {u : E ≃ₗᵢ[ℝ] E} {S : Submodule ℝ E} {x y : E}

theorem eq_of_add_sub {a b c d : E} (hs : a + b = c + d) (hd : a - b = c - d) : a = c := by
  apply smul_right_injective E (show (2:ℝ) ≠ 0 by norm_num)
  change (2:ℝ) • a = (2:ℝ) • c
  rw [two_smul, two_smul]
  calc
    a + a = (a+b) + (a-b) := by abel
    _ = (c+d) + (c-d) := by rw [hs,hd]
    _ = c + c := by abel

variable [FiniteDimensional ℝ E]

namespace Complete

theorem reverse_mem (h : Complete u S) (hx : x ∈ S) (n : ℤ) :
    S.reflection ((u ^ n) x) = (u ^ (-n)) (S.reflection x) := by
  have he := Submodule.reflection_mem_subspace_eq_self (h.even hx n)
  have ho := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg (h.odd hx n)
  rw [map_add, add_comm ((u ^ n) x)] at he
  rw [map_sub, neg_sub] at ho
  rw [Submodule.reflection_mem_subspace_eq_self hx]
  exact eq_of_add_sub he ho

theorem reverse_perp (h : Complete u S) (hx : x ∈ Sᗮ) (n : ℤ) :
    S.reflection ((u ^ n) x) = (u ^ (-n)) (S.reflection x) := by
  have he := Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg (h.even_perp hx n)
  have ho := Submodule.reflection_mem_subspace_eq_self (h.odd_perp hx n)
  rw [map_add, neg_add_rev] at he
  rw [map_sub, ← neg_sub_neg ((u ^ (-n)) x)] at ho
  rw [Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hx, map_neg]
  exact eq_of_add_sub he ho

theorem reverse (h : Complete u S) (x : E) (n : ℤ) :
    S.reflection ((u ^ n) x) = (u ^ (-n)) (S.reflection x) := by
  obtain ⟨v,hv,w,hw,rfl⟩ := S.exists_add_mem_mem_orthogonal x
  rw [map_add, map_add, map_add, map_add, h.reverse_mem hv, h.reverse_perp hw]

end Complete

theorem reversing (u : E ≃ₗᵢ[ℝ] E) (x : E) :
    ∃ r : E ≃ₗᵢ[ℝ] E, r x = x ∧ r * u = u⁻¹ * r := by
  obtain ⟨S,hx,h⟩ := complete_exists u x
  refine ⟨S.reflection, Submodule.reflection_mem_subspace_eq_self hx,?_⟩
  ext v
  simpa only [zpow_neg,zpow_one,LinearIsometryEquiv.coe_mul,Function.comp_apply] using h.reverse v 1

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
