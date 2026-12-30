module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! Measure the free two-point function in units of the local magnetic
variance. The remaining exponential factor sees the gap between cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far

open Filter MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum twoPoint)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites through_add_real)
open Equator.Window Equator.Window.Bridge
open Equator.Window.Ramp (Panel Label truth sites)
open Equator.Prior.Sheet (Thin window window_core cube_mono)
open Detect (Row Coupling coupling_pos)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β C D E γ N M H Q : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {r n m : ℕ} {c d : Site} {Λ S U V : Finset Site} {L R : Panel}

theorem expense_large (hc : 1 ≤ C) (hm : 2 ≤ m) :
    4096 ≤ expense C m ∧ (m:ℝ) ≤ expense C m := by
  have hu : (2:ℝ) ≤ m := by exact_mod_cast hm
  have h₁ : 1 ≤ 4*C*C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hc) hc
  have h₂ : (2*(m:ℝ))^6 ≤ expense C m := le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₁)
  constructor
  · refine le_trans ?_ h₂
    exact (show (4096:ℝ) = 4^6 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num)
      (by linarith) _)
  exact (show (m:ℝ) ≤ 2*m by linarith).trans
    ((le_self_pow₀ (by linarith) (by decide : (6:ℕ) ≠ 0)).trans h₂)

theorem density (hμ : Row β μ) (hd : 1 ≤ D) (hc : 1 ≤ C) (hm : 2 ≤ m)
    (hk : pointDecayConstant ≤ m) (hr : 1 ≤ r) :
    NonGaussian.Threshold.axial μ r ≤ 256 * expense C m ^ 2 * (D * Equator.Window.Prediction.magnetic μ r)^2 := by
  have h₁ : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h₂ := hμ.boxSum_pos r
  have h₃ := pointDecayConstant_pos
  have h₄ := expense_one hc hm
  have hp : pointDecayConstant ≤ expense C m ^ 2 := hk.trans
    ((expense_large hc hm).2.trans (le_self_pow₀ h₄ (by decide)))
  have he : boxSum μ r / (r:ℝ)^3 ≤ 8 * (D * Equator.Window.Prediction.magnetic μ r)^2 := by
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ ((r:ℝ)+1)^3 * (D * Equator.Window.Prediction.magnetic μ r)^2 := by
        rw [Detect.Window.Prediction.volume hμ]
        exact le_mul_of_one_le_left h₂.le (one_le_pow₀ hd)
      _ ≤ (2*(r:ℝ))^3 * (D * Equator.Window.Prediction.magnetic μ r)^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) (sq_nonneg _)
      _ = _ := by ring
  refine (hμ.axial_upper hr).trans ?_
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left he h₃.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

theorem normalized (hμ : Row β μ) (hd : 1 ≤ D) (hc : 1 ≤ C) (hm : 2 ≤ m)
    (hk : pointDecayConstant ≤ m) (hr : 1 ≤ r) (S : Finset Site) (x y : ↥Λ)
    (hxy : ((r+n:ℕ):ℝ) < dist x.val y.val) :
    response (freeGraph hμ.pos.le Λ) 1 x y ≤ 256 * expense C m ^ 2 * (D * Equator.Window.Prediction.magnetic μ r)^2 ∧
      Channel.fraction (freeGraph hμ.pos.le Λ) (observedSites Λ S) x y
        (256 * expense C m ^ 2 * (D * Equator.Window.Prediction.magnetic μ r)^2) ≤ Real.exp (-(n:ℝ)*Thermal.m β) := by
  have hyx : y.val - x.val ∉ box (r+n) := fun h => hxy.not_ge (by
    rw [dist_comm,dist_eq_norm]
    exact Critical.mem_box_norm.mp h)
  have he := axial_add_le_exp (Length.in_band hμ.band) r n
  rw [← hμ.state] at he
  have h₁ := (hμ.response_le_twoPoint le_rfl x y).trans
    ((hμ.twoPoint_le_axial_of_notMem hyx).trans he)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (density hμ hd hc hm hk hr)
    (Real.exp_pos _).le)
  have h₃ := Detect.Window.Prediction.magnetic_pos hμ r
  have h₄ := expense_one hc hm
  constructor
  · have hz : Real.exp (-(n:ℝ)*Thermal.m β) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp)
        (m_nonneg (Length.in_band hμ.band)))
    exact h₂.trans (mul_le_of_le_one_left (by positivity) hz)
  rw [Channel.fraction,div_le_iff₀ (by positivity)]
  exact (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans
    ((through_add_real _ (observedSites Λ S) x y).trans_le h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far
end
