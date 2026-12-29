module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Tip.Flow

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The strip data imply a common floor on all angular rays. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Filter Set Strip MeasureTheory Projection.Axis
open scoped Real Topology InnerProductSpace

variable {Y a c K ε : ℝ}

theorem tip_far (hY : 0 < Y) (ha : 0 < a) (hc : c ∈ Ioo (0:ℝ) 1) :
    Y < tip Y a c := by
  rw [tip,lt_sub_iff_add_lt,add_comm Y]
  exact (lt_div_iff₀ hc.1).mpr (mul_lt_of_lt_one_right (add_pos ha hY) hc.2)

theorem tip_eq (Y a c e : ℝ) : Tip.join a (tip Y a c)*e = leading e Y a c := by
  rw [Tip.join,leading,tip,add_sub_cancel,div_mul_eq_mul_div]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {A : ℝ → ℝ → ClosedSubmodule ℝ E} {ξ : ℝ → E} {e : ℝ}

theorem floor (hY : 0 < Y) (hε : 0 < ε) (hK : 0 ≤ K)
    (h : ∀ᶠ a : ℝ in atTop, ∀ b : ℝ, Y < b →
      ∃ (X : ℂ → E) (V : E) (d : ℝ), X 0 = ξ a ∧ Endpoint (A a b) (X 0) ∧
        Half.Bounded X ∧ (∀ t : ℝ, X t ∈ A a b) ∧ HasDerivAt (fun t : ℝ => X t) V 0 ∧
        Tip.join a b * e - ε ≤ (⟪X 0,V⟫_ℂ).im ∧ |d| ≤ ε ∧
        (∀ t : ℝ, ‖X t‖^2 ≤ ‖X 0‖^2 + d*base t + ε*base t^2) ∧
        (∀ t : ℝ, ‖X (t+π*Complex.I)‖^2 ≤ K)) :
    Strip.Common A ξ e 1 Y := by
  refine ⟨K+2*ε,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with a ha hp
  intro c hc
  obtain ⟨X,V,d,h₀,h₁,h₂,h₃,h₄,he,hd,hl,hu⟩ := ha _ (tip_far hY hp hc)
  rw [tip_eq] at he
  refine ⟨d,X,V,h₀,h₁,h₂,h₃,h₄,?_,?_,?_⟩
  · linarith only [he,hK,hε]
  · intro t
    linarith only [hl t,mul_nonneg (add_nonneg hK hε.le) (sq_nonneg (base t))]
  intro t
  have hi := ratio_mem t
  have hn : |1-2*ratio t| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hi.2],by linarith only [hi.1]⟩
  have hy : |d * (1-2*ratio t)| ≤ ε :=
    (abs_mul ..).trans_le ((mul_le_of_le_one_right (abs_nonneg _) hn).trans hd)
  linarith only [hu t,sq_nonneg ‖X 0‖,(abs_le.mp hy).1,hε]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
end
