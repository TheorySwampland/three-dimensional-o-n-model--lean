module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Seam.Trigger
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A point within half the initial physical scale lies in every native
wall of that chain. The sphere calculation uses the pole of the leg itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Registration.Patch.Cut (Packed OpenAt)
open Network.Flow.Mark (Book Space token)
open Network.Flow.Room (markSet mem_markSet pair_mark of_fit)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree (Branch Template)
open Letter.Period.Magnetic.Insertion.Tree.Route (Quiet)
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Marked

variable {κ : Type} {F : Frame κ} {M : Model F} {g : Graph} {w Y : Atlas.Space}
    (a : Marked g)


theorem chart_radius {z : Atlas.Space} (hz : ‖z‖ = 1) (hY : ‖Y‖ = 1)
    {x : Point 2} {d : ℝ} (hd : 0 < d)
    (hi : Atlas.unit x * d ≤ dist (Atlas.chart z x) (-z))
    (hh : dist Y (Atlas.chart z x) < Atlas.unit x * d / 2) :
    Y ≠ -z ∧ QFTInfra.Foundation.radius (Atlas.coord z Y - x) < d := by
  have hp := mul_pos (Atlas.unit_pos x) hd
  have hn : Y ≠ -z := by
    rintro rfl
    rw [dist_comm] at hh
    linarith only [hp,hi,hh]
  let y := Atlas.coord z Y
  have he : Atlas.chart z y = Y := Atlas.chart_coord hz hY hn
  have h₁ := dist_triangle (Atlas.chart z x) Y (-z)
  rw [dist_comm (Atlas.chart z x) Y,← he] at h₁
  rw [Graph.chart_pole hz,Graph.chart_pole hz] at h₁
  rw [Graph.chart_pole hz] at hi
  rw [← he] at hh
  have h₂ : Real.sqrt (Atlas.unit x) ≤ 2*Real.sqrt (Atlas.unit y) := by
    linarith only [hi,hh,h₁]
  have h₃ : Atlas.unit x * QFTInfra.Foundation.radius (y-x) ≤ 2 * dist (Atlas.chart z y) (Atlas.chart z x) := by
    rw [Atlas.chart_dist,Real.sqrt_mul (Atlas.unit_pos y).le]
    have h₄ := mul_le_mul_of_nonneg_right h₂ (Real.sqrt_nonneg (Atlas.unit x))
    rw [← sq,Real.sq_sqrt (Atlas.unit_pos x).le] at h₄
    linarith only [mul_le_mul_of_nonneg_right h₄
      (show 0 ≤ QFTInfra.Foundation.radius (y-x) from Real.sqrt_nonneg _)]
  exact ⟨hn,lt_of_mul_lt_mul_left (h₃.trans_lt (by linarith only [hh])) (Atlas.unit_pos x).le⟩

theorem active_inside (hg : Packed M g) (hY : ‖Y‖ = 1)
    (h : dist Y (g.point a.i) < g.initialScale a.i / 2) : a.active F Y = true := by
  have hi := ((Graph.initial_le (g := g) F.ratio_ge a.i).trans
    (le_mul_of_one_le_left (g.final_pos F.ratio_ge a.i).le M.guard_pos)).trans (hg.internal _)
  obtain ⟨hn,hy⟩ := chart_radius (g.unit a.i) hY (g.word.2 a.i).first_pos hi h
  have he : (g.word.2 a.i).seat.1 = (g.word.2 a.i).center := by cases g.word.2 a.i <;> rfl
  have hr : (g.word.2 a.i).seat.2.val = (g.word.2 a.i).first := by cases g.word.2 a.i <;> rfl
  rw [active,Stitch.nativeSide,ite_eq_right hn]
  apply decide_eq_true
  change QFTInfra.Foundation.radius (_ - (g.word.2 a.i).seat.1) < (g.word.2 a.i).seat.2.val * F.ratio.val ^ a.j
  rw [he,hr]
  exact hy.trans_le (le_mul_of_one_le_right (g.word.2 a.i).first_pos.le
    (one_le_pow₀ F.ratio_ge))

theorem active_parent (hf : Fit F) (hg : Packed M g) (hY : ‖Y‖ = 1)
    {b : Marked g} (he : g.Enclosed M.guard F.ratio.val a.i b.i)
    (h : a.active F Y = true) : b.active F Y = true := by
  have hd : 4 ≤ M.guard := by
    linarith only [Spherical.Projection.Registration.Patch.Cut.guard hf M,hf.one]
  have hw := g.hole_weaken (A := 1) one_pos (by linarith only [hd]) b.i
  have hh : g.holeScale 1 b.i ≤ g.initialScale b.i :=
    mul_le_mul_of_nonneg_left ((g.word.2 b.i).hole_le le_rfl) (Atlas.unit_pos _).le
  apply b.active_inside hg hY
  unfold Graph.Enclosed at he
  linarith only [he,hw,hh,a.active_near hf hg hY h,g.initial_pos b.i,
    mul_le_mul_of_nonneg_right hd (g.final_pos F.ratio_ge a.i).le,g.final_pos F.ratio_ge a.i,
    dist_triangle Y (g.point a.i) (g.point b.i)]

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
