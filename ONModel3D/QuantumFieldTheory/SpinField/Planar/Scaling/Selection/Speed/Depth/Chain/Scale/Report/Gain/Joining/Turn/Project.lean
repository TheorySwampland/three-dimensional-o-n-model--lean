module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.SinglePair

/-! Project an invariant activity at the origin. Translation invariance lets the same identity hold at every site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Recovery.Letter.Restart.Symmetry (site_add)
open Stress.Fixed.Construction.Mesh.Root (embed)

theorem still (g : Group3) : site g.1 0 = 0 := by
  have h := site_add g.1 0 0
  rw [zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem center_move (x : Support.Space F u r {0}) : Start.move F u r 0 x = x := by
  apply N.ext
  intro L
  rw [Start.move,N.eval_reindex]
  refine congrArg (N.eval _ x) (Network.Table.ext fun a => ?_)
  rw [N.pre_apply]
  apply congrArg L
  apply Subtype.ext
  change Letter.Period.Magnetic.Placement.translate (r • embed 0) a.val = a.val
  rw [map_zero,smul_zero]
  refine congrArg (fun t => (⟨a.val.1,t⟩ : Family)) ?_
  funext i
  change Letter.Period.Magnetic.Placement.shift 0 (a.val.2 i) = a.val.2 i
  cases a.val.2 i <;> simp [Letter.Period.Magnetic.Placement.shift]

variable {A : ℝ} {x : Bundle.Activity F u r}

theorem Balanced.origin (h : Balanced η A x) : Fixed η (x.1 0) := by
  intro g
  have hh := h g {0} {0} (by rw [Finset.image_singleton,still])
  rw [Bundle.view_one,center_move] at hh
  simpa only [Support.toSlot_single] using hh.slot

theorem Balanced.project (h : Balanced η A x) (hx : x ∈ Bundle.homogeneous F u r A)
    (i : Site) : Fixed η (x.1 i) := by
  rw [Bundle.homogeneous_project x hx i 0]
  exact h.origin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
