module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Move

/-! The singleton injection and projection preserve the signed sector. -/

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

open Acceleration.Bundle (Sheet flat get)
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (fixed)
open Critical

theorem extend (F : Frame κ) (u r A : ℝ) (η : Wide) :
    Enlarges (singles F u η) (activities F u r A η) where
  project x hx := ⟨Bundle.homogeneous_project x hx.1,hx.2.project hx.1⟩
  inject := by
    intro x hx
    refine ⟨Bundle.homogeneous_enlarge.inject x hx.1,fun g X Y e => ?_⟩
    subst Y
    by_cases he : X.card = 1
    · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp he
      rw [Finset.image_singleton,Bundle.view_one,Bundle.view_one]
      change Paired η g (Start.move F u r i (Support.toSingle r (x i)))
        (Start.move F u r (site g.1 i) (Support.toSingle r (x (site g.1 i))))
      rw [hx.1 (site g.1 i) i]
      exact ((hx.2 i g).single r).move i
    have hh : (X.image (site g.1)).card ≠ 1 := by
      rwa [Finset.card_image_of_injective _ (site g.1).injective]
    rw [Bundle.view_zero he,Bundle.view_zero hh]
    exact paired_zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
