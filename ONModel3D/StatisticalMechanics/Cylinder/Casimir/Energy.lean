module

public import ONModel3D.StatisticalMechanics.Cylinder.Casimir.Equation
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Skew-adjointness at unit speed identifies the Casimir quadratic
form as the sum of the squared norms of the coordinate derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir

open Finset
open scoped InnerProductSpace Matrix

variable {N d : ℕ+} {i j : Fin N} {R : Action N d} {c c' : ℝ}

theorem inner_action (hR : IsType R) (g : GroupO N) (x y : Carrier d) :
    ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  LinearIsometry.inner_map_map (⟨R g, hR.2.2 g⟩ : Carrier d →ₗᵢ[ℂ] Carrier d) _ _

theorem skew (hR : IsType R) (i j : Fin N) (x y : Carrier d) :
    ⟪D hR i j x, y⟫_ℂ + ⟪x, D hR i j y⟫_ℂ = 0 := by
  by_cases hij : i = j
  · subst j; simp [D_self]
  have hd := HasDerivAt.inner ℂ (hasDerivAt_rot hR hij x) (hasDerivAt_rot hR hij y)
  simp only [inner_action hR, rot_zero, map_one] at hd
  rw [add_comm]
  exact hd.unique (hasDerivAt_const 0 _)

theorem operator_energy (hR : IsType R) (v : Carrier d) :
    ⟪v, (regular_type hR).operator v⟫_ℂ =
      ((∑ i, ∑ j ∈ Ioi i, ‖D hR i j v‖ ^ 2 : ℝ) : ℂ) := by
  rw [Regular.operator_apply, inner_neg_right]
  simp only [inner_sum, ← sum_neg_distrib, Complex.ofReal_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  refine (neg_eq_of_add_eq_zero_left (skew hR i j v (D hR i j v))).trans ?_
  rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]

theorem energy (hR : IsType R) (hc : HasCasimir R c) (v : Carrier d) :
    (∑ i, ∑ j ∈ Ioi i, ‖D hR i j v‖ ^ 2) = c * ‖v‖ ^ 2 := by
  have he : (regular_type hR).operator v = (c:ℂ) • v :=
    ((regular_type hR).operator_apply v).trans (equation hR hc v)
  apply Complex.ofReal_injective
  rw [← operator_energy, he, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_pow]

theorem unit (d : ℕ+) : ∃ v : Carrier d, ‖v‖ = 1 :=
  ⟨PiLp.single 2 0 (1:ℂ), by rw [PiLp.norm_single, norm_one]⟩

theorem nonneg (hR : IsType R) (hc : HasCasimir R c) : 0 ≤ c := by
  obtain ⟨v, hv⟩ := unit d
  have he := energy hR hc v
  rw [hv, one_pow, mul_one] at he
  exact (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans_eq he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Casimir
end
