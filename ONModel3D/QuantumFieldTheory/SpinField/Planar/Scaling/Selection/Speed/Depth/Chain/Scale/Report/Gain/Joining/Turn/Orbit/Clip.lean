module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Projection

/-! Cutting out a cube preserves covariance of all graph coordinates. Supports that leave the cube vanish on both sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow Acceleration
open Slot (Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site point_linear)
open Calibration.Symmetry
open Support (Space Fiber)
open Acceleration.Bundle (Activity Sheet)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r A : ℝ} {X Y : Finset Site}
    {η θ : Wide} {g : Group3}

open Recovery.Letter.Restart.Symmetry (site_box)
open Draw.Local (clip view_clip)
open Finset

theorem image_box (g : Group3) (X : Finset Site) (s : ℕ) :
    X.image (site g.1) ⊆ box s ↔ X ⊆ box s := by
  constructor
  · exact fun h x hx => (site_box g.1 s x).mpr (h (mem_image_of_mem _ hx))
  intro h x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (site_box g.1 s y).mp (h hy)

theorem clip_preserves (s : ℕ) {x : Activity F u r}
    (hx : x ∈ covariantGraph F u r A η) :
    clip F u r (box s) x ∈ covariantGraph F u r A η := by
  intro g X Y e
  subst Y
  rw [view_clip,view_clip]
  by_cases h : X ⊆ box s
  · rw [ite_eq_left h,ite_eq_left ((image_box g X s).mpr h)]
    exact hx _ _ _ rfl
  rw [ite_eq_right h,ite_eq_right (mt (image_box g X s).mp h)]
  exact paired_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
