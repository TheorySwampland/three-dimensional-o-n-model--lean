module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Alone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Measure
import Mathlib.Tactic.Positivity

/-! Physical parameters of an input layer. Only a single-cell transfer needs a separate linear operator. -/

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
open Acceleration.Scalar

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {c D B : ℝ} {i : Finset (Cell (n*b))}

structure Stage (M : Model F) (E U : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (n b : ℕ) (ha : 0 ≤ A) (c D B : ℝ) where
  width : 0 < n
  scale : 4 ≤ b
  threshold : 16 ≤ A
  room : A ≤ 3*M.radius
  gap : 2*M.radius ≤ A
  S : U →L[ℝ] E
  P : Finset (Cell n) → N Graph →L[ℝ] U
  anchor : Anchor (n*b)
  point : Cell (n*b) → Common E →L[ℝ] Common E
  cost : ∀ y, 1 + ‖S‖*‖P y‖ ≤ D
  minimum : 1 ≤ D
  factor : 0 < c
  slope : (b:ℝ)^M.exponent ≤ B
  unit : ∀ x, ‖point x‖ ≤ D * (B * exp (M.toll A) * 2)

namespace Stage

variable (w : Stage M E U n b ha c D B)

include w in
theorem positive : 0 < b := Nat.lt_of_lt_of_le (by decide) w.scale

include w in
theorem finite : 0 ≤ B := (Real.rpow_nonneg (Nat.cast_nonneg b) _).trans w.slope

theorem toll (h : 0 ≤ A) : 0 ≤ M.toll A := by
  have hm := M.loss_pos
  have hr := M.radius_pos
  have hg := gapRate_pos F.ratio.val
  have hv := Network.Volume.unitVolume_pos
  unfold Model.toll edgeCost
  positivity

def target := seat w.anchor w.positive

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost
end
