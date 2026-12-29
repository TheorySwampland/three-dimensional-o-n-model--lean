module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Window
import Mathlib.Tactic.Linarith

/-! At fixed design and report size, the Gaussian root is a
continuous function of the spin configuration. The majorant uses
the twelfth moment of the independent Gaussian observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Grid

variable {I : Type} [Fintype I] {ν : Grid.Law} {T : Grid.Table I}
    {a B M L : ℝ} {r : ℕ}

theorem continuous_chain (h : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (M : ℝ) (p : Part) (n : ℕ) :
    Continuous fun y => chain ν M p T y n := by
  classical
  apply Continuous.const_mul
  refine continuous_finsetSum _ fun i _ => ?_
  by_cases hi : Included T M n i
  · simp only [ite_eq_left hi]
    refine continuous_finsetSum _ fun b _ => continuous_const.mul ?_
    exact Posterior.continuous_mixed
      (fun u => (h.signal ν (Or.inl rfl) u).window ha hB)
      (fun k b j => (h.velocity k b j).window ha hB) n i b
  simp only [ite_eq_right hi]
  exact continuous_const

theorem continuous_strain (h : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B)
    (M : ℝ) (p : Part) : Continuous (strain ν M p T) :=
  (continuous_chain h ha hB M p 2).add (continuous_chain h ha hB M p 3)

theorem strain_majorant (h : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hL : ∀ u σ, |T.signal u σ| ≤ L) (p : Part) (σ : Ω) (ξ : I × Fin 2 → ℝ) :
    ‖strain ν M p T (report T σ ξ)‖ ≤
      1 + (factor a B M I)^2 * (1 + Fintype.card (I × Fin 2) * L^12 + twelfth ξ) := by
  let X (u : I × Fin 2) := T.signal u σ
  let f := strain ν M p T (report T σ ξ)
  have hh : |f|^2 ≤ (factor a B M I)^2 * (1 + twelfth X + twelfth ξ) := by
    let _ : Nonempty I := ⟨T.root⟩
    have hb := strain_bound h ha hB hM p (report T σ ξ)
    refine (pow_le_pow_left₀ (abs_nonneg _) hb 2).trans ?_
    rw [mul_pow,← pow_mul]
    unfold factor
    rw [mul_pow (_ * _ * _),← pow_mul,mul_assoc (_ ^ 2) (_ ^ _)]
    exact mul_le_mul_of_nonneg_left (size_six X ξ) (sq_nonneg _)
  have ht : twelfth X ≤ Fintype.card (I × Fin 2) * L^12 := twelfth_le fun u => hL u σ
  rw [Real.norm_eq_abs]
  have he : |f| ≤ 1 + |f|^2 := by nlinarith only [sq_nonneg (|f|-1),sq_nonneg |f|]
  refine he.trans ?_
  exact add_le_add le_rfl (hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add le_rfl ht) le_rfl) (sq_nonneg _)))

theorem continuous_root (h : Regular ν r a B T) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hL : ∀ u σ, |T.signal u σ| ≤ L) (hc : ∀ u, Continuous (T.signal u)) (p : Part) :
    Continuous (root ν M p T) := by
  let W := fun ξ : I × Fin 2 → ℝ =>
    1 + (factor a B M I)^2 * (1 + Fintype.card (I × Fin 2) * L^12 + twelfth ξ)
  have hi : Integrable W (noise I) :=
    (integrable_const _).add (((integrable_const
      (1 + (Fintype.card (I × Fin 2) : ℝ) * L^12)).add (noise_integral I).1).const_mul _)
  have hs := continuous_strain h ha hB M p
  exact continuous_of_dominated (F := fun σ ξ => strain ν M p T (report T σ ξ))
    (fun σ => (hs.comp (continuous_pi fun u =>
      continuous_const.add (continuous_apply u))).aestronglyMeasurable)
    (fun σ => Eventually.of_forall (strain_majorant h ha hB hM hL p σ))
    hi (Eventually.of_forall fun ξ =>
      hs.comp (continuous_pi fun u => (hc u).add continuous_const))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
