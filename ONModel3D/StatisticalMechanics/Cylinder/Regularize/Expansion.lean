module

public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Action
public import ONModel3D.StatisticalMechanics.Cylinder.Regularize.Estimate

/-! A single Fock character in a stabilizer integral. The total
bound for the matrix elements is its dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize

open MeasureTheory Filter Restriction Model Finset
open Character (haar)
open scoped ComplexConjugate

variable {N d L : ℕ+} {R : Action N d} {r : ℕ}

theorem continuous_factor (hR : IsType R) (g : GroupO N) (A : Module.End ℂ (Carrier d)) :
    Continuous (fun h : H N => conj (LinearMap.trace ℂ _ (R (g * h.val) * A))) :=
  Complex.continuous_conj.comp ((Model.continuous_trace hR A).comp
    (continuous_const.mul continuous_subtypeVal))

theorem K_character (hR : IsType R) (g : GroupO N) (A : Module.End ℂ (Carrier d))
    (a : Occupation) :
    K R g A (Fock.character a) = ∑ i : Index N a, K R g A (entry i) := by
  simp only [K, character_expand, mul_sum]
  refine integral_finsetSum _ fun i _ => ?_
  exact ((continuous_factor hR g A).mul (entry_continuous i)).integrable_of_hasCompactSupport
    (.of_compactSpace _)

theorem entry_bound (hR : IsType R) (g : GroupO N) {a : Occupation} (i : Index N a) :
    ‖K R g 1 (entry i)‖ ≤ 1 := by
  rw [K_one]
  have he := Character.bound_shift hR (W := Space N a) (U := action N a)
    (action_continuous (N := N) (a := a)) (action_norm (N := N) (a := a)) g
    (basis N a i) (basis N a i)
  rw [basis_norm i, one_mul] at he
  exact he

theorem character_bound (hR : IsType R) (g : GroupO N) (a : Occupation) :
    ‖K R g 1 (Fock.character a)‖ ≤ (Module.finrank ℂ (polarization N a) : ℝ) := by
  rw [K_character hR]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => entry_bound hR g i)).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, card N a, mul_one]

theorem K_partition (hR : IsType R) (hr : 0 < r) (g : GroupO N) (A : Module.End ℂ (Carrier d))
    (y : Square L) :
    HasSum (fun a => Fock.weight r (Fock.translation y) a * K R g A (Fock.character a))
      (K R g A (Fock.partition r (Fock.translation y))) :=
  Fock.integral_partition hr (Fock.translation_zero y) (Fock.translation_add y)
    (Fock.translation_norm y) (continuous_factor hR g A)

theorem partition_bound (hR : IsType R) (hr : 0 < r) (g : GroupO N) (y : Square L) :
    ‖K R g 1 (Fock.partition r (Fock.translation y))‖ ≤ Real.exp (Shape.d N * Shape.B r) := by
  refine (K_partition hR hr g 1 y).norm_le_of_bounded (Fock.dimension_sum N hr) fun a => ?_
  rw [norm_mul, Fock.norm_phase (Fock.translation_norm y), mul_comm]
  exact mul_le_mul_of_nonneg_right (character_bound hR g a) (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Regularize
end
