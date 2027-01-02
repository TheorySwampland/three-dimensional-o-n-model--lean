module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local.Canvas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A geometric envelope on the fivefold ball controls both higher
derivatives on the doubled ball of the pressure tower. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local

open Finset Reference Atlas Pressure.Geometry
open Spherical.Projection (Canvas height rate)
open Real (exp)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {ξ₀ τ r B R C : ℝ}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => Body n ha W
local notation "X" => (Cell n → U)
local notation "read" => Record.coordinate (ha := ha) (G := W)
local notation "S" => active n A ha


variable {f : (Cell n → U) → Body n ha W}

namespace Small

def fee (R B : ℝ) := max (2*(2*B/R)/R) (2*(2*(2*B/R)/R)/R)

theorem regular (h : Summation ha ξ₀) (hn : 0 < n) (p : Triple f)
    (hf : Pieces f) (hs : Small f (reduce (reduce (reduce ξ₀))) (R+R+R+R+R) B)
    (hr : 0 < R) (hb : 0 ≤ B) (hc : fee R B ≤ C)
    (J : (Cell n → U) →L[ℝ] Body n ha W) :
    Tuning.Regular (fun x => J x + f x) (fun x => J + p.D x) R C := by
  have h₁ := (le_max_left ..).trans hc
  have h₂ := (le_max_right ..).trans hc
  have h₀ : 0 ≤ C := (show 0 ≤ 2*(2*B/R)/R by positivity).trans h₁
  have hx (i : Finset (Cell n)) (hi : i ∈ S) :=
    (hs i hi).high (p.after ((read) i)) (hf i hi).1 (hf i hi).2 hr h.1 hb
  refine p.regular J hr.le h₀ (fun x hy => ?_) (fun x hx₁ y hy => ?_)
  · refine le_trans ?_ h₁
    refine (p.A x).opNorm_le_bound (by positivity) fun z => ?_
    refine h.linear hn (p.A x z) (by positivity) fun i hi => ?_
    rw [← mul_assoc]
    exact ((p.after ((read) i)).A x).le_of_opNorm_le
      ((hx i hi).1 x (by linarith only [hy,hr])) z
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  refine (p.A x - p.A y).opNorm_le_bound (by positivity) fun z => ?_
  refine h.linear hn ((p.A x - p.A y) z) (by positivity) fun i hi => ?_
  rw [_root_.sub_apply,ContinuousLinearMap.comp_sub,← mul_assoc,← mul_assoc]
  exact ((p.after ((read) i)).A x - (p.after ((read) i)).A y).le_of_opNorm_le
    ((hx i hi).2 x hx₁ y hy) z

end Small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Local
end
