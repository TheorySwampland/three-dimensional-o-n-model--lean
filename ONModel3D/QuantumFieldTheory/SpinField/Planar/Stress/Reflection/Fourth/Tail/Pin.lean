module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Jensen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Pin
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Derivative
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Leg
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Field
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Field
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Pin
import Mathlib.Tactic.Ring

/-! # The opposite pin loss is at most twice the uniform cross response -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Arm



open Construction.WallGate WallGate.Angle WallGate.Hole
open PhaseDiagram LayerBridge LayerBridge.Twist Stiffness.Slab Real

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J : E → ℝ}
    {a b : V → ℝ} {C : ℝ}

private theorem tilted_loss_pos (hJ : ∀ e, 0 ≤ J e) (ha : ∀ x, 0 < a x) (hb : ∀ x, 0 ≤ b x) :
    tilted u v J a b 1 - tilted u v J a b (-1) ≤
      2 * cross u v J a b * tilted u v J a b 1 := by
  classical
  have hg (k : V ⊕ V) : 0 ≤ Sum.elim a b k := by
    cases k with
    | inl x => exact (ha x).le
    | inr x => exact hb x
  have hd (k : V ⊕ V) : turn V k = 0 ∨ turn V k = -1 := by
    cases k <;> simp [turn]
  have hs (x : V) : ∃ k, site V k = x ∧ 0 < Sum.elim a b k :=
    ⟨.inl x, rfl, ha x⟩
  obtain ⟨f, hf, he⟩ := exists_defect
    (differentiable_legValue (N := 2) (i := 0) (j := 1) (u := u) (v := v)
      (J := J) (κ := site V) (g := Sum.elim a b) (d := turn V)) (legValue_neg (by decide))
      (leg_period hd)
  have hk : deriv f 0 = -((cross u v J a b : ℝ) : ℂ) * f 0 := by
    rw [← second_angle hf he, second_legValue, curvature_pair, ← he 0]
    simp
  have ht := Tail.antipode hf (located_of_strip he (leg_strip hJ hg hd hs))
    (angular_growth he hJ hg hd) hk
  have hv (θ : ℝ) : ‖f (1 - Complex.cos θ)‖ = tilted u v J a b (Circle.exp θ) := by
    rw [he, norm_leg]
  have h₀ : ‖f 0‖ = tilted u v J a b 1 := by simpa using hv 0
  have hπ : Circle.exp π = -1 := by
    apply Circle.ext
    simp [Circle.coe_exp, Complex.exp_pi_mul_I]
  have h₂ : ‖f 2‖ = tilted u v J a b (-1) := by
    simpa [hπ, show (1 : ℂ) + 1 = 2 by norm_num] using hv π
  rwa [h₀, h₂] at ht

theorem tilted_loss (hJ : ∀ e, 0 ≤ J e) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x) :
    tilted u v J a b 1 - tilted u v J a b (-1) ≤
      2 * cross u v J a b * tilted u v J a b 1 := by
  have h₀ := (continuous_tilted_first u v J a b 1).continuousWithinAt
    (s := Set.Ioi (0 : ℝ)) (x := 0) |>.tendsto
  have hπ := (continuous_tilted_first u v J a b (-1)).continuousWithinAt
    (s := Set.Ioi (0 : ℝ)) (x := 0) |>.tendsto
  have hc := (continuous_cross_first u v J a b).continuousWithinAt
    (s := Set.Ioi (0 : ℝ)) (x := 0) |>.tendsto
  have h := le_of_tendsto_of_tendsto (h₀.sub hπ) ((hc.const_mul 2).mul h₀) (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact tilted_loss_pos hJ (fun x => add_pos_of_nonneg_of_pos (ha x) ht) hb)
  simpa only [add_zero] using h

variable [DecidableEq V] {S T : Finset V}

theorem pin_loss (hJ : 0 ≤ J) (hd : Disjoint S T)
    (hc : ∀ t : ℝ, 0 < t → cross u v J (pinField S t) (pinField T t) ≤ C) :
    let W := graphWeight u v J
    Twist.joint S T W 1 1 - Twist.joint S T W 1 (fun _ => -1) ≤
      2 * C * Twist.joint S T W 1 1 := by
  have ht (z : Circle) := tendsto_star (S ∪ T) id (fixAngles S 1 (fun _ => z))
    (continuous_graphWeight u v J)
  simp only [star_tilted hd] at ht
  refine le_of_tendsto_of_tendsto ((ht 1).sub (ht (-1))) ((ht 1).const_mul (2 * C)) ?_
  filter_upwards [eventually_gt_atTop 0] with t h
  rw [← sub_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (scale_pos _ _).le
  exact (tilted_loss hJ (pinField_nonneg S h.le) (pinField_nonneg T h.le)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc t h) zero_le_two)
      (tilted_pos _ _ _ _ _ _).le)

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
