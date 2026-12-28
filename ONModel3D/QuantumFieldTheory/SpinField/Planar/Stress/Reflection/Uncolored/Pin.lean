module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Angle
import Mathlib.Tactic.Ring

/-!
# Pinning the far end at the transverse angle

The vertical source tends to a common pin on the far set. Its normalizing
factor depends only on that set and the strength of the source. The
comparison holds before dividing by either conditional partition sum.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge MeasureTheory Filter
open LayerBridge.Twist (graphWeight fixAngles quarter pinned joint)
open scoped Topology

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (S T : Finset V) (x y : E → V) (J : E → ℝ)

theorem tilted_zero (a : V → Circle) :
    tilted S T x y J a 0 = pinned S (graphWeight x y J) a := by
  simp only [tilted, Twist.star, zero_mul, Real.exp_zero, mul_one, pinned]

theorem tendsto_tilted (a : V → Circle) :
    Tendsto (fun t => tilted S T x y J a t / Twist.scale T t) atTop
      (𝓝 (joint S T (graphWeight x y J) a (fun _ => quarter))) := by
  have hc : Continuous (fun z => graphWeight x y J (fixAngles S a z)) :=
    (Twist.continuous_graphWeight x y J).comp ((Twist.continuous_fixAngles S).comp
      ((continuous_const (y := a)).prodMk continuous_id))
  have h := Twist.tendsto_star T id (fun _ => quarter) hc
  simpa only [tilted, joint, pinned, Twist.fixAngles_union, Function.comp_def, id_eq] using h

variable {S T J} {q : V → V}

theorem tilt_compare (hJ : 0 ≤ J) (hq : ∀ i ∈ S, q i ∈ S) (hd : Disjoint S T)
    (a : V → Circle) {t : ℝ} (ht : 0 ≤ t) :
    (∑ r, tilted S T x y J (orient q a r) 0) * tilted S T x y J 1 t ≤
      tilted S T x y J 1 0 * ∑ r, tilted S T x y J (orient q a r) t := by
  have ha (i) : |(XY.re ∘ a) i| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe _)
  have h := total_compare x y hJ hq hd ha (b := fun i => |XY.im (a i)|)
    (fun _ => abs_nonneg _) ht
  rw [← sum_tilted, ← sum_tilted, total_one, total_one, mul_left_comm,
    mul_assoc (Fintype.card (V → Bool) : ℝ)] at h
  exact le_of_mul_le_mul_left h (by positivity)

theorem pin_compare (hJ : 0 ≤ J) (hq : ∀ i ∈ S, q i ∈ S) (hd : Disjoint S T)
    (a : V → Circle) :
    (∑ r, pinned S (graphWeight x y J) (orient q a r)) *
      joint S T (graphWeight x y J) 1 (fun _ => quarter) ≤
    pinned S (graphWeight x y J) 1 *
      ∑ r, joint S T (graphWeight x y J) (orient q a r) (fun _ => quarter) := by
  have hl := tendsto_tilted S T x y J 1
  have hr := tendsto_finsetSum Finset.univ (fun r _ => tendsto_tilted S T x y J (orient q a r))
  apply le_of_tendsto_of_tendsto
    (hl.const_mul (∑ r, pinned S (graphWeight x y J) (orient q a r)))
    (hr.const_mul (pinned S (graphWeight x y J) 1))
  filter_upwards [eventually_ge_atTop 0] with t ht
  have he := tilt_compare x y hJ hq hd a ht
  simp only [tilted_zero] at he
  rw [← Finset.sum_div, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (Twist.scale_pos T t).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
