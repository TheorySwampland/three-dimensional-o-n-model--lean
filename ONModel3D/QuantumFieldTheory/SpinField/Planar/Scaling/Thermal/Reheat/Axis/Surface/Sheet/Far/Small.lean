module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far.Normalize
import Mathlib.Tactic.Linarith

/-! At unit radius there need be no mass window. The bounded spin
covariance supplies the high moment directly. -/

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

variable {I K F : Type} [Fintype I] [DecidableEq I] [Fintype K] [Fintype F]

private theorem eighth (A : Channel I K) (g : NonGaussian.Bridge.Graph I F) (J : Finset I)
    (i j : Fin 2) (x y : I) : A.moment g J i j x y 8 ≤ 2^8 := by
  rw [A.moment_joint]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := (2:ℝ)^8) ?_).trans ?_
  · exact ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_pow,abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (A.cov_bound g J _ _ i j x y) 8
  simp

theorem unit_second (a : Detect.Window.Bridge.Calibration β μ D C γ)
    (hm : 2 ≤ m) (A : Channel ↥Λ K) (hh : 1 ≤ H) (S : Finset Site)
    (x y : ↥Λ) (i j : Fin 2)
    (hb : response (freeGraph a.free.pos.le Λ) 1 x y ≤
      256 * expense C m ^ 2 * (D * Equator.Window.Prediction.magnetic μ 1)^2) :
    A.moment (freeGraph a.free.pos.le Λ) (observedSites Λ S) i j x y 2 ≤
      (256 * expense C m ^ 2) * ((D * Equator.Window.Prediction.magnetic μ 1)^2)^2 *
        (H^25 * Channel.fraction (freeGraph a.free.pos.le Λ) (observedSites Λ S) x y
          (256 * expense C m ^ 2 * (D * Equator.Window.Prediction.magnetic μ 1)^2)
          + 2 * (root 1 S x.val * root 1 S y.val)^13 / H) := by
  have hx := one_le_mul_of_one_le_of_one_le (root_one le_rfl S x.val) (root_one le_rfl S y.val)
  have he := (expense_large a.constant hm).1
  have hp : 1/8 ≤ (D * Equator.Window.Prediction.magnetic μ 1)^2 := by
    have h := Detect.Window.Prediction.volume a.free D 1
    have hl := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) a.one) (a.free.one_le_boxSum 1)
    norm_num at h
    linarith only [h,hl]
  apply A.second_bound _ _ i j x y (by linarith : 0 < (D * Equator.Window.Prediction.magnetic μ 1)^2)
    (by positivity) hx hh hb le_rfl
  refine (eighth A _ _ _ _ _ _).trans ?_
  calc
    _ = (256:ℝ) * 4096^2 * (1/8)^8 * 1^84 := by norm_num
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far
end
