module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Seam.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Far
import Mathlib.Tactic.Linarith

/-! A wall can be active only close to its native centre. Other
separated walls miss the same point irrespective of their chart poles. -/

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


def active (a : Marked g) (F : Frame κ) (Y : Atlas.Space) :=
  Stitch.nativeSide (g.pole a.i) Y F.ratio (g.word.2 a.i).seat a.j

theorem active_near (hf : Fit F) (hg : Packed M g) (hY : ‖Y‖ = 1)
    (h : a.active F Y = true) :
    dist Y (g.point a.i) < 2 * g.finalScale F.ratio.val a.i := by
  have hl : 2 ≤ M.guard := by
    linarith only [Spherical.Projection.Registration.Patch.Cut.guard hf M,hf.one]
  have hi := (mul_le_mul_of_nonneg_right hl
    (Graph.final_pos (g := g) F.ratio_ge a.i).le).trans (hg.internal _)
  unfold active Stitch.nativeSide at h
  split at h
  · contradiction
  next hn =>
    exact Stitch.disk_hit F Y hY a.i a.j (by have := a.hj; omega) hi hn h

theorem active_apart (hf : Fit F) (hg : Packed M g) (hY : ‖Y‖ = 1)
    {b : Marked g} (hs : g.Separate M.guard F.ratio.val a.i b.i)
    (h : a.active F Y = true) : b.active F Y = false := by
  apply Bool.eq_false_of_not_eq_true
  intro hb
  have hl : 2 ≤ M.guard := by
    linarith only [Spherical.Projection.Registration.Patch.Cut.guard hf M,hf.one]
  unfold Graph.Separate at hs
  linarith only [hs,a.active_near hf hg hY h,b.active_near hf hg hY hb,
    mul_le_mul_of_nonneg_right hl (g.final_pos F.ratio_ge a.i).le,
    mul_le_mul_of_nonneg_right hl (g.final_pos F.ratio_ge b.i).le,
    dist_triangle (g.point a.i) Y (g.point b.i),dist_comm (g.point a.i) Y]

theorem active_below {k : ℕ} (hk : k < a.j) (h : a.active F Y = false) :
    Stitch.nativeSide (g.pole a.i) Y F.ratio (g.word.2 a.i).seat k = false := by
  unfold active Stitch.nativeSide at h
  unfold Stitch.nativeSide
  split
  · rfl
  next hn =>
    rw [ite_eq_right hn] at h
    apply Bool.eq_false_of_not_eq_true
    intro ht
    have he := of_decide_eq_true ht
    have hs : (Book.sphere F.ratio (g.word.2 a.i).seat k).2.val ≤
        (Book.sphere F.ratio (g.word.2 a.i).seat a.j).2.val :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ F.ratio_ge hk.le)
        (g.word.2 a.i).seat.2.property.le
    exact (of_decide_eq_false h) (he.trans_le hs)

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
