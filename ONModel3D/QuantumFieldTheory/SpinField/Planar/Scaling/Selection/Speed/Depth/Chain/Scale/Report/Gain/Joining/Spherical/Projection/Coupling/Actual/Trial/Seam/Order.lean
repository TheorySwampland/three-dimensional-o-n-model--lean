module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Seam.Disk
import Mathlib.Tactic.Linarith

/-! On a legal projection, strict containment and disjointness recover
the native order of the original physical apertures. -/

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


local notation "O" => g.place w
variable (hf : Fit F) (hg : Packed M g) (hw : ‖w‖ = 1) (hc : OpenAt M w g)
    {i j : Fin g.word.1}

theorem not_within {x y : Item} (hf : Fit F) (h : Apart F.protect F.ratio.val x y) :
    ¬Within F.protect F.ratio.val x y := by
  intro hi
  unfold Apart at h
  unfold Within at hi
  have hy := ((y.hole_le hf.one).trans (y.first_le F.ratio_ge)).trans
    (le_mul_of_one_le_left (y.last_pos F.ratio_ge).le hf.one)
  linarith only [h,hi,hy,mul_pos hf.pos (x.last_pos F.ratio_ge)]

include hf hg hw hc

theorem enclosed (h : Within F.protect F.ratio.val ((O).2 i) ((O).2 j)) :
    g.Enclosed M.guard F.ratio.val i j := by
  have hd := Spherical.Projection.Registration.Patch.Cut.guard hf M
  have hn : i ≠ j := by
    intro he
    subst i
    exact Room.within_excludes (of_fit hf) h h
  rcases hg.safety hn with he|he|he
  · exact (not_within hf (he.place hc hd hf.one F.ratio_ge hw) h).elim
  · exact he
  exact (Room.within_excludes (of_fit hf) h (he.place hc hd hf.one F.ratio_ge hw)).elim

theorem separate_of_no_containment (hne : i ≠ j)
    (h₁ : ¬ Within F.protect F.ratio.val ((O).2 i) ((O).2 j))
    (h₂ : ¬ Within F.protect F.ratio.val ((O).2 j) ((O).2 i)) :
    g.Separate M.guard F.ratio.val i j := by
  have hd := Spherical.Projection.Registration.Patch.Cut.guard hf M
  rcases hg.safety hne with he|he|he
  · exact he
  · exact (h₁ (he.place hc hd hf.one F.ratio_ge hw)).elim
  exact (h₂ (he.place hc hd hf.one F.ratio_ge hw)).elim

end Marked

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
