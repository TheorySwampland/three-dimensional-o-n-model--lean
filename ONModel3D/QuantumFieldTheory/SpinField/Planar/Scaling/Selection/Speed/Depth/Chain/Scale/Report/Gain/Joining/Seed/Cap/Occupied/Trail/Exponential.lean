module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Trail.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Pairing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Take a single cubic constant for every trial radius, including the initial horizon and both terminal charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Trail

open Network Network.Flow Spherical
open Spherical.Atlas.Gap (outerCost)
open Occupied.History (Cloud)
open Real (exp log)
open scoped Classical

variable {κ : Type} {F : Frame κ}

def account (M : Projection.Registration.Model F) (K ζ A W : ℝ) :=
  4 * (K * (Cloud.final F ζ (limit M) * exp ζ)^2) * exp A * exp A *
    (exp (rate F ζ * log W))^2

def slope (F : Frame κ) (ζ V : ℝ) :=
  2 * (ζ * gapRate F.ratio.val * outerCost * V)

theorem fixed_price (M : Projection.Registration.Model F) (K ζ A W V t : ℝ) :
    Occupied.terminal (endCost M K ζ (V*t)) A * (exp (rate F ζ * log W))^2 =
      account M K ζ A W * exp (slope F ζ V*t) := by
  let a := ζ * gapRate F.ratio.val * outerCost * V
  have hs : startPrice F ζ (V*t) = exp ζ * exp (a*t) := by
    rw [startPrice,← Real.exp_add]
    unfold a
    congr 1
    ring
  have he : exp (slope F ζ V*t) = (exp (a*t))^2 := by
    rw [pow_two,← Real.exp_add]
    unfold a slope
    congr 1
    ring
  rw [he,Occupied.terminal,endCost,hs,account]
  ring

theorem exponential (M : Projection.Registration.Model F) (K ζ A W V : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ R : ℕ, Occupied.terminal (endCost M K ζ (V * Energy.volume R)) A *
      (exp (rate F ζ * log W))^2 ≤ exp (C * Energy.volume R) := by
  let a := account M K ζ A W
  let b := slope F ζ V
  refine ⟨1+|a|+|b|,(le_add_of_nonneg_right (abs_nonneg a)).trans
    (le_add_of_nonneg_right (abs_nonneg b)),fun R => ?_⟩
  have hv : (1:ℝ) ≤ Energy.volume R := Nat.one_le_cast.mpr (pow_pos (Nat.succ_pos R) 3)
  have hp : a ≤ exp ((1+|a|) * Energy.volume R) := by
    refine (le_abs_self a).trans ((le_add_of_nonneg_left zero_le_one).trans ?_)
    exact (le_mul_of_one_le_right (by positivity) hv).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  rw [fixed_price,add_mul (1+|a|),Real.exp_add]
  exact mul_le_mul hp (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self b)
    (zero_le_one.trans hv))) (Real.exp_pos _).le (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Trail
end
