module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip.Guarded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Inward.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A new arm at the clipped insertion radius respects every auxiliary center. Small-height centers necessarily stay outside an old retained mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip

open Network Network.Flow
open Network.Flow.Mark (Book)
open Critical (Spacing)
open Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {κ : Type} {F : Frame κ}
    {B : Spacing} {a b c d : ℕ} {t : Item} {D : ℝ}

set_option maxHeartbeats 700000

open Spherical.Projection.Registration (Model)
open Seed.Cap.Occupied.History (Cloud)
variable {M : Model F} {u v g : Graph} {p : Cloud}
open Spherical.Atlas (Space)
open Inward (Inside Cutoff)
variable {y : Space} {s d : ℝ} {G : Frame κ} {L : Cutoff}

theorem inside_guard (hv : Inside M v y s) (hs : 2*s ≤ adaptive p d g y) : Guarded M p v := by
  intro i j
  have hl := adaptive_contains (p.member j) d g y
  have hd : max (dist y (p.point j)) (p.height j) ≤
      dist (v.point i) y + max (dist (v.point i) (p.point j)) (p.height j) := by
    rw [dist_comm (v.point i) y]
    exact max_le ((dist_triangle _ _ _).trans (add_le_add le_rfl (le_max_left ..)))
      ((le_max_right ..).trans (le_add_of_nonneg_left dist_nonneg))
  have hx := (p.pos j).le.trans (le_max_right (dist (v.point i) (p.point j)) _)
  have h₀ : 0 ≤ dist (v.point i) y := dist_nonneg
  linarith only [hv i,hs,hl,hd,hx,h₀]

theorem guard_scale (hL : 4 ≤ L.factor) (hd : 0 < d)
    (hv : Inside M v y (Inward.scale G L d g y).val) : Guarded M L.cloud v := by
  have h₁ : 2 ≤ L.factor := (by norm_num : (2:ℝ) ≤ 4).trans hL
  exact inside_guard hv ((mul_le_mul_of_nonneg_right h₁
    (Inward.scale G L d g y).property.le).trans (Inward.scale_bounds G hL hd g y).1)

theorem Guarded.away (h : Guarded M p g) (hM : 64 ≤ M.guard)
    (i : Fin g.word.1) (j : p.I) (hs : s ≤ g.finalScale F.ratio.val i) (hh : p.height j < s) :
    2*s ≤ dist (g.point i) (p.point j) := by
  have hx := (p.pos j).trans hh
  have hu := mul_le_mul hM hs hx.le (zero_le_one.trans M.guard_pos)
  have ht := h i j
  by_contra! hd
  have he := max_lt hd (hh.trans (by linarith only [hx]))
  linarith only [ht,hu,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Strip
end
