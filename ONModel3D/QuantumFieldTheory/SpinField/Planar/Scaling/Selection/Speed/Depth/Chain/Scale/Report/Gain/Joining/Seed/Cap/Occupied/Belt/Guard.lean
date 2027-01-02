module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Distance
import Mathlib.Tactic.Linarith

/-! Use a middle graph registered at the original guard in the final chart. Decreasing the guard enlarges every available hole and reduces the reserved radius of each component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Network Network.Flow Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Lens (View)
open Folded (Full)
open scoped Classical

variable {κ : Type} {F : Frame κ} {c : Point 2} {r U : ℝ} {b : Bool}
    {v : View F c r} {M m : Model F} {J g : Graph}

theorem lower (hh : 4*m.guard ≤ M.guard) (J : Graph) (i : Fin J.word.1) :
    m.guard * J.finalScale F.ratio.val i ≤ M.guard * J.finalScale F.ratio.val i :=
  mul_le_mul_of_nonneg_right (by linarith only [m.guard_pos,hh]) (J.final_pos F.ratio_ge i).le

theorem enclosed (hh : 4*m.guard ≤ M.guard) {i j : Fin J.word.1}
    (h : J.Enclosed M.guard F.ratio.val i j) :
    J.Enclosed m.guard F.ratio.val i j := by
  have hp := J.hole_weaken (zero_lt_one.trans_le m.guard_pos) hh j
  have hd := mul_pos (zero_lt_one.trans_le M.guard_pos) (J.final_pos F.ratio_ge i)
  unfold Graph.Enclosed at h ⊢
  linarith only [h,hp,hd,lower hh J i,dist_nonneg (x := J.point i) (y := J.point j)]

theorem full (hh : 4*m.guard ≤ M.guard) (hj : Full M J) : Full m J := by
  refine ⟨⟨?_,fun i => (lower hh J i).trans (hj.internal i),
    fun i => (lower hh J i).trans (hj.small i)⟩,hj.tuned,hj.small_center⟩
  intro i j he
  rcases hj.safety he with h|h|h
  · exact Or.inl ((add_le_add (lower hh J i) (lower hh J j)).trans_lt h)
  · exact Or.inr (Or.inl (enclosed hh h))
  exact Or.inr (Or.inr (enclosed hh h))

theorem Loose.lowered (he : Loose v M.guard U b J g) (hh : 4*m.guard ≤ M.guard) :
    Loose v m.guard U b J g :=
  fun i j => (add_le_add (lower hh J i) le_rfl).trans_lt (he i j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
