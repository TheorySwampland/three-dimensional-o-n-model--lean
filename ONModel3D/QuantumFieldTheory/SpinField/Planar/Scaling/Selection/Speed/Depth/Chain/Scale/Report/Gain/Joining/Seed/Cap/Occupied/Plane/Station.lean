module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Priced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cover
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Assign the original stations to actual spherical cells before deciding which stations are occupied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested Separate)
open Letter.Period.Magnetic.Initial.Place (blank stack_mem)
open Letter.Period.Magnetic.Placement (Layout inside_place)
open Mixed (Graph)
open Slot (Mass Local point scale)
open Pressure.Convolution (Carried)
open Finset
open QFTInfra.Foundation (Point)
open Recovery.Layer.Match
open scoped Classical

variable {κ : Type} {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b u : ℝ} {M : Projection.Registration.Model F} {θ : Wide}
    {k n N₀ : ℕ} {V X : Finset Site}

def assign (hn : 0 < n) (N₀ : ℕ) (i : Site) :=
  (Atlas.cover hn (Atlas.chart_norm Atlas.north (Stair.point N₀ i))).choose

theorem assignment (hn : 0 < n) (N₀ : ℕ) (i : Site) :
    dist (Atlas.chart Atlas.north (Stair.point N₀ i)) (assign hn N₀ i).center ≤ 2 * (1/(n:ℝ)) := by
  refine (Atlas.cover hn (Atlas.chart_norm Atlas.north (Stair.point N₀ i))).choose_spec.trans_eq ?_
  rw [Atlas.gap]
  ring

theorem sharp (x : Point 2) : QFTInfra.Foundation.radius x ≤ 7/4 * ‖x‖ := by
  have hb (i : Fin 3) : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm x i) 2
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Fin.sum_univ_three]
  nlinarith only [hb 0,hb 1,hb 2,sq_nonneg ‖x‖]

theorem retained (h : Priced l θ G b M) {x : Item} {z : Point 2} {s : ℝ}
    (hs : ‖x.center-z‖ + G.protect * x.last G.ratio.val < s) :
    dist (Atlas.chart Atlas.north x.center) (Atlas.chart Atlas.north z) +
      M.guard * (Atlas.unit x.center * x.last F.ratio.val) ≤ 7/4*s := by
  have hl := Folded.last_le (zero_le_one.trans M.guard_pos) F.ratio_ge x
  rw [← h.ratio] at hs
  have hh := mul_le_mul_of_nonneg_right h.guard (x.last_pos F.ratio_ge).le
  have hp := mul_nonneg (zero_le_one.trans M.guard_pos) (x.last_pos F.ratio_ge).le
  have hd := (Atlas.chart_short Atlas.north x.center z).trans (sharp _)
  linarith only [hs,hl,hh,hp,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
