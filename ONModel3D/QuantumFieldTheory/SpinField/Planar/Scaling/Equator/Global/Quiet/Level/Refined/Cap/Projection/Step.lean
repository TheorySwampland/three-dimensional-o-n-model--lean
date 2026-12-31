module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Projection.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Projection.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A weak estimate against the unit ball with an exponentially
small norm error interpolates to the target Hilbert norm. Each
step reduces the required source radius by a fixed factor. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Projection

open Real
open scoped RealInnerProductSpace

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : E →ₗ[ℝ] H} {L : E →ₗ[ℝ] ℝ} {v : E} {P : ℝ} {m n : ℕ}

structure Weak (T : E →ₗ[ℝ] H) (L : E →ₗ[ℝ] ℝ) (P : ℝ) (m : ℕ) : Prop where
  nonnegative : 0 ≤ P
  contract : ∀ z, ‖T z‖ ≤ ‖z‖
  price : ∀ s : ℝ, 1 ≤ s → ∀ v : E, ∀ b : ℝ, 0 ≤ b →
    (∀ z : E, ‖z‖ ≤ 1 → ⟪T z,T v⟫ ≤ b) →
    |L v| ≤ P * cost m s * (b + exp (-s)*‖v‖)

theorem Weak.small (h : Weak T L P m) (hv : ‖T v‖ ≤ 1) (hn : ‖v‖ ≤ 1) :
    |L v| ≤ P*(cost m 1 * 2) := by
  have hp := h.nonnegative
  have hh : ∀ z : E, ‖z‖ ≤ 1 → ⟪T z,T v⟫ ≤ 1 := by
    intro z hz
    exact (real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ((h.contract _).trans hz))
  rw [← mul_assoc]
  refine (h.price 1 le_rfl v 1 zero_le_one hh).trans
    (mul_le_mul_of_nonneg_left ?_ (by unfold cost; positivity))
  have he : exp (-1) ≤ 1 := exp_le_one_iff.mpr (by norm_num)
  linarith only [mul_le_of_le_one_right (exp_pos (-1)).le hn,he]

theorem Weak.step (h : Weak T L P m) (hv : ‖T v‖ ≤ 1) (hn : ‖v‖ ≤ exp ((n:ℝ)+1)) :
    ∃ w : E, ‖T w‖ ≤ 1 ∧ ‖w‖ ≤ exp n ∧ |L v| ≤ |L w| + P * term m n := by
  have hp := h.nonnegative
  have hr : 1 ≤ exp (n:ℝ) := one_le_exp (by positivity)
  obtain ⟨w,hw,hu,he⟩ := residual h.contract hv hr
  have hs : 1 ≤ 2*((n:ℝ)+1) := by linarith only [Nat.cast_nonneg (α := ℝ) n]
  have hz : ‖v-w‖ ≤ 2*exp ((n:ℝ)+1) := by
    have hh := exp_le_exp.mpr (le_add_of_nonneg_right (a := (n:ℝ)) zero_le_one)
    linarith only [norm_sub_le v w,hn,hw,hh]
  have hm : exp (-(2*((n:ℝ)+1)))*‖v-w‖ ≤ 2*exp (-(n:ℝ)) := by
    refine (mul_le_mul_of_nonneg_left hz (exp_pos _).le).trans ?_
    rw [mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) zero_le_two
  have hc := h.price _ hs (v-w) _ (by positivity : 0 ≤ 5*(exp (n:ℝ))⁻¹) he
  rw [map_sub,← exp_neg] at hc
  refine ⟨w,hu,hw,?_⟩
  rw [add_comm,← sub_le_iff_le_add]
  refine (abs_sub_abs_le_abs_sub (L v) (L w)).trans (hc.trans ?_)
  rw [term,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [hm]) (by unfold cost; positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Projection
