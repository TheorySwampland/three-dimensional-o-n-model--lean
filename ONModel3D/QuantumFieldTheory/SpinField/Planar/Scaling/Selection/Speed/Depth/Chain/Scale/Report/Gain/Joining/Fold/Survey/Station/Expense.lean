module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A quadratic prediction width beats the cardinality of the initial box and every requested precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Reference Critical Finset Real Filter
open Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Recovery.Letter (Word)
open Radial.Magnetic.Word.Cluster (Cell)
open Radial.Magnetic.Word.Track (Screened Room RealStep Sides report)
open Radial.Magnetic.Word.Probe (size)
open Radial.Magnetic.Word.Collar (base base_pow)
open Carrier.Tier (Route)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical

variable {B j M b m n h : ℕ} {c D : ℝ}

theorem box_bound (B j : ℕ) :
    ((box (2*size B j)).card:ℝ) ≤ (9*exp (B*(j:ℝ)))^3 := by
  have he : 1 ≤ exp (B*(j:ℝ)) := one_le_exp_iff.mpr (by positivity)
  have hs : (size B j:ℝ) ≤ exp (B*(j:ℝ)) + 1 :=
    (Nat.ceil_lt_add_one (exp_pos _).le).le
  rw [box_card,Nat.cast_pow]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  push_cast
  linarith only [hs,he]

theorem cheap (hD : 0 ≤ D) (hc : 0 < c) (b M B : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      4*charge b (box (2*size B j)) c D (j^2) ≤ base j ^ M := by
  let T := 4*3*(b:ℝ)*9^3*D
  have hT : 0 ≤ T := by unfold T; positivity
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop).eventually_ge_atTop
      ((T+3*B+M)/c)] with j hj ht
  have hs : T ≤ exp T := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have h₁ : 4*charge b (box (2*size B j)) c D (j^2) ≤
      T*exp (B*(j:ℝ))^3*exp (-(c*(j:ℝ)^2)) := by
    rw [charge,Nat.cast_pow]
    refine le_trans ?_ (show 4*(3*(b:ℝ)*((9*exp (B*(j:ℝ)))^3 *
      (D*exp (-(c*(j:ℝ)^2))))) = _ by unfold T; ring).le
    have h := box_bound B j
    gcongr
  refine h₁.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs (by positivity)) (exp_pos _).le).trans ?_)
  rw [base_pow,← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp ht) (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left hj' hT]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
