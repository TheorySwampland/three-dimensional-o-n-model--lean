module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Turn
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! The first two variations of the exchange energy and the weighted
edge bound, ising-ii/center.md, lines 29–35, and os/vector/shell.md,
lines 29–44. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open PhaseDiagram
open PhaseDiagram.Length (pole norm_pole inner_pole pole_apply)
open scoped InnerProductSpace

variable {I E : Type*} {N : ℕ+} [Fintype E] (u v : E → I) (J : E → ℝ)

theorem changes_exchange (a j : Fin N) (r : I → ℝ) :
    Changes a j r (exchange u v J) (fun σ => -current u v J a j r σ) := by
  intro t σ
  simp only [exchange, current, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun e _ => ?_
  have h := HasDerivAt.inner ℝ (hasDerivAt_turn a j r t σ (u e))
    (hasDerivAt_turn a j r t σ (v e))
  refine (h.const_mul (J e)).congr_deriv ?_
  rw [real_inner_smul_right, real_inner_smul_left, (generator a j).skew]
  ring

theorem changes_current (a j : Fin N) (r : I → ℝ) :
    Changes a j r (current u v J a j r) (response u v J a j r) := by
  intro t σ
  let B := (generator a j).op
  have hB (i : I) : HasDerivAt (fun z => B (turn a j r z σ i).val)
      (r i • B (B (turn a j r t σ i).val)) t := by
    simpa only [Function.comp_def, map_smul, B] using
      B.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_turn a j r t σ i)
  unfold current response
  refine HasDerivAt.fun_sum (u := Finset.univ) fun e _ => ?_
  have h := HasDerivAt.inner ℝ (hasDerivAt_turn a j r t σ (u e)) (hB (v e))
  refine (h.const_mul (J e * (r (u e) - r (v e)))).congr_deriv ?_
  unfold B
  rw [real_inner_smul_right, real_inner_smul_left, (generator a j).skew]
  ring

private theorem continuous_value (i : I) :
    Continuous (fun σ : I → Spin N => (σ i).val) :=
  continuous_subtypeVal.comp (continuous_apply i)

theorem continuous_current (a j : Fin N) (r : I → ℝ) :
    Continuous (current u v J a j r) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    ((continuous_value (u e)).inner (𝕜 := ℝ)
      ((generator a j).op.continuous.comp (continuous_value (v e))))

theorem continuous_response (a j : Fin N) (r : I → ℝ) :
    Continuous (response u v J a j r) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    (((generator a j).op.continuous.comp (continuous_value (u e))).inner (𝕜 := ℝ)
      ((generator a j).op.continuous.comp (continuous_value (v e))))

variable {J} {a j : Fin N}

theorem response_le (hJ : ∀ e, 0 ≤ J e) (haj : a ≠ j) (r : I → ℝ) (σ : I → Spin N) :
    response u v J a j r σ ≤ cost u v J r := by
  have hc (x : SpinSpace N) : ‖(generator a j).op x‖ ≤ ‖x‖ :=
    Infrared.norm_planeGenerator_apply_le (norm_pole j) (norm_pole a)
      (by rw [inner_pole, pole_apply, ite_eq_right haj.symm]) x
  refine Finset.sum_le_sum fun e _ =>
    mul_le_of_le_one_right (mul_nonneg (hJ e) (sq_nonneg _)) ?_
  refine (real_inner_le_norm _ _).trans ?_
  exact (mul_le_mul (hc _) (hc _) (norm_nonneg _) (norm_nonneg _)).trans (by simp)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
