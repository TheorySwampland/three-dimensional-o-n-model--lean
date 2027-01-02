module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Wrap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Support

/-! An exterior cap on the measured sphere is the affine image of the cap on the unit sphere. Its reader and inverse Gram matrix are transported together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Transport

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Network Critical
open WordJet (Direction)
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Network.Flow.Mark (Space Book Leg placeLeg affine)
open QFTInfra.Foundation (Point radius)
open Graph.Exterior.Measured
open scoped Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {g : Sphere}
    {c : Option (Fin F.ends.count)} {j : ℕ} {z : Point 2}
open Gram (position localize)
open Graph.Exterior.Charge (scene)
open Reconcile.Dynamic (dual)
open Network.Flow.Room (unit_power)

variable [Fintype κ] [DecidableEq κ] (b : Book κ)
    (L : Space Direction →ₗ[Direction] Direction)
    (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3))
    (hg : ∃ a : ℤ, g.2.val = F.period^a)

include hf hg in
theorem empty (j : ℕ) :
    Reconcile.Dynamic.state b L (dual b L) F (scene F none g j) =
      Touch.through F b L (dual b L) g j 1 := by
  change Reconcile.Dynamic.state b L (dual b L) F (Flow.ring g j) = _
  rw [← Flow.Joint.Density.Annulus.vacant_join (Flow.ring g j),Touch.wrap b L (dual b L) hf
    (Flow.Joint.Density.Annulus.vacant_enclosure hg),state_one b L (dual b L) hf,Touch.through_apply]

include hf hp hg

theorem inner (i : Fin F.ends.count) (j : ℕ) :
    Reconcile.Dynamic.state b L (dual b L) F (scene F (some i) g j) =
      Touch.through F b L (dual b L) (Flow.resize F.ratio g) j
        (Flow.Mark.word Direction ((F.ends.inner i).at F.ends.unit g)) := by
  have e := Flow.Room.core_enclosure hf hp hg i
  rw [scene,Frame.core',Touch.wrap b L (dual b L) hf e,
    state_plain b L (dual b L) hf e.proper.legal (Flow.Pattern.plain _ _ _),Touch.through_apply]

theorem state (c : Option (Fin F.ends.count)) (j : ℕ) :
    Reconcile.Dynamic.state b L (dual b L) F (scene F c g j) =
      affine Direction g (Reconcile.Dynamic.state b (localize L g) (dual b (localize L g)) F
        (scene F c Frame.unit j)) := by
  cases c with
  | none =>
    rw [empty b L hf hg,empty b _ hf (unit_power F),Gram.marked,Gram.origin,map_one (affine Direction g)]
  | some i =>
    rw [inner b L hf hp hg,inner b _ hf hp (unit_power F),Gram.marked,
      Gram.resized,Gram.origin,Flow.Mark.affine_pattern]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Transport
end
