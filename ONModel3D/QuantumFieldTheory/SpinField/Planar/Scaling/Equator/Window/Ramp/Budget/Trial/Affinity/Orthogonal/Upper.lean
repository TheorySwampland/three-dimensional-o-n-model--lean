module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Angle
import Mathlib.Tactic.Ring

/-! The angle-averaged density at any fixed table costs at most
the aligned free-angle excess. A perpendicular aligned pin has
a matching lower bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored Stress.Fixed.Construction.WallGate

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {δ : ℝ} {q : V → V}

theorem pin_upper (hd : Disjoint S T) (hJ : 0 ≤ J)
    (hor : Orbit S T (graphWeight x y J) δ)
    (hc : ∀ t : ℝ, 0 < t → Angle.cross x y J (Angle.pinField S t) (Angle.pinField T t) ≤ δ)
    (a : V → Circle) (z : Circle) :
    let W := graphWeight x y J
    even S T W a (fun _ => z) * (∫ w, W w ∂XY.product V) ≤
      Real.exp (3*δ^2) * (pinned S W a * pinned T W 1) := by
  intro W
  have hw : Continuous W := continuous_graphWeight x y J
  have hp : ∀ w, 0 < W w := graphWeight_pos _ _ _
  have ht := total_pos hw hp
  obtain ⟨K,hK,hF,_⟩ := Hole.pin_profile hJ hd hc
  have h₁ : wiredMass S T W (fun _ => ()) a * pinned S W 1 ≤
      wiredMass S T W (fun _ => ()) 1 * pinned S W a := by
    unfold W
    rw [graphWeight_eq]
    exact wired_ratio hd _ _ hJ a
  have h₂ := Tube.wired_upper hd hJ hF hK
  rw [Tube.wired_eq_div,marginal,← mul_div_assoc,
    div_le_div_iff₀ (pinned_pos T hw hp 1) ht] at h₂
  have h₃ : wiredMass S T W (fun _ => ()) a * (∫ w, W w ∂XY.product V) ≤
      Real.exp (2*δ^2) * (pinned S W a * pinned T W 1) := by
    apply le_of_mul_le_mul_right _ (pinned_pos S hw hp 1)
    rw [mul_right_comm]
    refine (mul_le_mul_of_nonneg_right h₁ ht.le).trans ?_
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right h₂ (pinned_pos S hw hp a).le).trans_eq (by
      unfold W
      ring)
  refine (mul_le_mul_of_nonneg_right (even_wired hor hw a z) ht.le).trans ?_
  rw [mul_assoc,show 3*δ^2 = δ^2+2*δ^2 by ring,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le

theorem axis (hd : Disjoint S T) (hJ : 0 ≤ J)
    (hc : ∀ t : ℝ, 0 < t → Angle.cross x y J (Angle.pinField S t) (Angle.pinField T t) ≤ δ) :
    let W := graphWeight x y J
    pinned S W 1 * pinned T W 1 ≤
      Real.exp (2*δ^2) * (joint S T W 1 (fun _ => quarter) * ∫ w, W w ∂XY.product V) := by
  intro W
  have hw : Continuous W := continuous_graphWeight x y J
  have hp : ∀ w, 0 < W w := graphWeight_pos _ _ _
  have ht := total_pos hw hp
  obtain ⟨K,hK,hF,_⟩ := Hole.pin_profile hJ hd hc
  have hl := Tube.marginal_le_wired (x := x) (y := y) hd hJ
  rw [Tube.wired_eq_div,marginal,div_le_div_iff₀ ht (pinned_pos T hw hp 1)] at hl
  have hu := le_of_mul_le_mul_left (Tube.paired_mass hw (Tube.pair_upper hF hK))
    (by norm_num : (0:ℝ) < 2)
  exact hl.trans ((mul_le_mul_of_nonneg_right hu ht.le).trans_eq (mul_assoc ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal
