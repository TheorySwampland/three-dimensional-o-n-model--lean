module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Energy
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Gradient
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Increase

/-!
# Comparison rules for local phase curvature
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}

variable {q : E → Charge I} {d b : E → ℝ} {C D : ℝ}

theorem Energy.mono (h : Energy q A d C) (hle : C ≤ D) : Energy q A d D := by
  filter_upwards [h] with t ht
  exact ht.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
    zero_le_two)

theorem basic (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (d : E → ℝ) :
    Energy q A d (∑ e, A e * d e ^ 2) := by
  refine Eventually.of_forall fun t => ?_
  have h := LayerBridge.Twist.partition_gradient q hA (fun e => t * d e)
  have hc := Real.log_le_log (XY.partition_pos q A 1) h
  rw [Real.log_mul (Real.exp_pos _).ne' (XY.partition_pos _ _ _).ne', Real.log_exp] at hc
  apply sub_le_iff_le_add.mpr
  refine hc.trans_eq ?_
  simp only [mul_pow, Finset.mul_sum, mul_left_comm (A _) (t^2)]
  rfl

theorem Energy.scale (h : Energy q A d C) (s : ℝ) : Energy q A (s • d) (s^2 * C) := by
  have he : Tendsto (fun t : ℝ => t * s) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul] using! (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).mul_const s
  filter_upwards [he.eventually h] with t ht
  have hu : turn (s • d) t = turn d (t*s) := by
    funext e
    simp only [turn, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hu]
  simpa only [mul_assoc, mul_pow] using ht

theorem Energy.add (h : Energy q A d C) (h' : Energy q A b D) (hA : ∀ e, 0 ≤ A e) :
    Energy q A (d+b) (2 * (C+D)) := by
  filter_upwards [h, h'] with t hu hv
  have he : turn (d+b) t = turn d t * turn b t := by
    funext e
    simp [turn, mul_add, Circle.exp_add]
  have hl := Real.log_le_log (XY.partition_pos q A (turn d t / turn b t))
    (LayerBridge.Twist.partition_le q hA _)
  rw [he]
  linarith only [hu, hv, log_opposite q hA (turn b t) (turn d t), hl]

theorem Energy.increase {B : E → ℝ} (h : Energy q A d C) (hB : ∀ e, 0 ≤ B e)
    (hBA : ∀ e, B e ≤ A e) : Energy q B d C := by
  filter_upwards [h] with t ht
  have hp (W : E → ℝ) (u : E → Circle) := XY.partition_pos q W u
  have hu := LayerBridge.Twist.partition_ratio q hB hBA (turn d t)
  have hh := Real.log_le_log (mul_pos (hp _ _) (hp _ _)) hu
  simp only [Real.log_mul (hp _ _).ne' (hp _ _).ne'] at hh
  linarith only [hh,ht]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
