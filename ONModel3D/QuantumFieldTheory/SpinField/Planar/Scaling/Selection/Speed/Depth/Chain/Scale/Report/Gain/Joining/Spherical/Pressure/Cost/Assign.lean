module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Single
import Mathlib.Tactic.Positivity

/-! A multi-cell input taken by itself is reassigned at the cost of a single atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost


open Reference Atlas Pressure.Geometry Finset Translation.Vacuum
open Spherical.Projection.Registration
open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {n b : ℕ}
    {A : ℝ} {ha : 0 ≤ A} {u : Finset (Object (Cell (n*b)))}

open Spherical.Projection.Carrier
open Real (exp)

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hn : 0 < n) (hb' : 4 ≤ b) (hb : 0 < b) (hA : 16 ≤ A) (hL : A ≤ 3*M.radius)
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U) (hu : u ∈ source n b A ha)
    (y : Finset (Cell n))

variable {i : Finset (Cell (n*b))} (a : Anchor (n*b))

theorem assign_fee {D B : ℝ} (ht : (contact (n*b) A ha).Connected i)
    (hd : 1+‖S‖*‖P‖ ≤ D) (hB : (b:ℝ)^M.exponent ≤ B) :
    ‖assign (alone_route hb a i) hn hb' ht hA hL S P‖ ≤
      D * (B * exp (M.toll A * i.card) * 2) := by
  have h : 0 ≤ D := (show (0:ℝ) ≤ 1+‖S‖*‖P‖ by positivity).trans hd
  refine (assign_cost ..).trans (mul_le_mul hd ?_ (by positivity) h)
  exact mul_le_mul_of_nonneg_right ((Model.assign_bound ..).trans
    (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le)) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
