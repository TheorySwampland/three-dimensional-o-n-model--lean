module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Draw.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Slope
import Mathlib.Tactic.Linarith

/-! Only the derivative at the origin averages the two deterministic transitions.
The full map uses a fresh choice for each separated component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid

open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)
    (a : Bool → Anchor (n*b))

set_option maxHeartbeats 440000
set_option synthInstance.maxHeartbeats 140000

namespace Terms

variable {w} (q : Terms w k p δ R Z H L C)

variable (m : Cost.Gauge (canvas (n*b) ha) (Common E) (Common E) k b p c D H)
    (he : x.Even m)

variable [CompleteSpace E]

attribute [local irreducible] Geometry.source Cost.Stage.dispatch

section

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {g : Layer V} {l : Layer W}
    (r s t : Layer.Combine g l R C L)

private theorem half_first (h : ∀ i ∈ g.S, ∀ z, r.single i z =
    (2:ℝ)⁻¹ • (s.single i z + t.single i z)) :
    r.first = (2:ℝ)⁻¹ • (s.first + t.first) := by
  rw [r.first_sum,s.first_sum,t.first_sum,← sum_add_distrib,Finset.smul_sum]
  exact sum_congr rfl fun i hi => ContinuousLinearMap.ext (h i hi)

private theorem half_bound (h : r.first = (2:ℝ)⁻¹ • (s.first + t.first))
    (hs : ‖s.first‖ ≤ L-1) (ht : ‖t.first‖ ≤ L-1) :
    ‖r.first‖ ≤ L-1 := by
  rw [h,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr two_pos.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add hs ht)) (inv_nonneg.mpr two_pos.le)).trans ?_
  linarith

end

theorem paired_first :
    (q.paired x y a m he).first =
      (2:ℝ)⁻¹ • (((q.branch a false).transition x y m he).first +
        ((q.branch a true).transition x y m he).first) :=
  half_first (q.paired x y a m he) ((q.branch a false).transition x y m he)
    ((q.branch a true).transition x y m he) (fun _ hi => q.direct_average x y a m he hi)

theorem paired_derivative :
    (q.paired x y a m he).derivative 0 =
      (2:ℝ)⁻¹ • (((q.branch a false).transition x y m he).derivative 0 +
        ((q.branch a true).transition x y m he).derivative 0) := by
  rw [Layer.Combine.first_eq _ (q.paired_raw x y a m he),
    Layer.Combine.first_eq _ ((q.branch a false).raw x y m he),
    Layer.Combine.first_eq _ ((q.branch a true).raw x y m he)]
  exact q.paired_first x y a m he

theorem paired_bound {T : ℝ} (ht : 0 ≤ T) (hl : T*(b:ℝ)^3 ≤ L-1)
    (h : ∀ e i, i ∈ active (n*b) A ha → ‖operator (Draw.stage w a e) m i‖ ≤ T) :
    ‖(q.paired x y a m he).first‖ ≤ L-1 := by
  exact half_bound (q.paired x y a m he) ((q.branch a false).transition x y m he)
    ((q.branch a true).transition x y m he) (q.paired_first x y a m he)
    ((q.branch a false).first_bound x y m he ht hl (h false))
    ((q.branch a true).first_bound x y m he ht hl (h true))

theorem paired_point (i : Cell (n*b)) (v : Body (n*b) ha (Common E)) :
    (q.paired x y a m he).single ({i} : Finset (Cell (n*b))) v =
      put ha {Cell.parent w.positive i}
        (Spherical.Projection.Price.weight b p (4*k) 1 •
          w.point i (centered m {i} (Record.coordinate {i} v))) := by
  have hi : ({i} : Finset (Cell (n*b))) ∈ active (n*b) A ha :=
    (canvas (n*b) ha).point i
  refine (q.direct_average x y a m he hi v).trans ?_
  refine (congrArg ((2:ℝ)⁻¹ • ·) (congrArg₂ (· + ·)
    ((q.branch a false).point x y m he i v) ((q.branch a true).point x y m he i v))).trans ?_
  exact (congrArg ((2:ℝ)⁻¹ • ·) (two_smul ℝ _).symm).trans
    (inv_smul_smul₀ (two_ne_zero : (2:ℝ) ≠ 0) _)

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
