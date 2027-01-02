module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Restrict.Pass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Crown
import Mathlib.Tactic.Abel

/-! Allow a new reader depending on the particular marked word. Its agreement on one old combination and at most two additional templates survives the final outer observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Restrict

open Network Network.Flow Finset WordJet
open Flow.Mark (Space Book token)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (state dual erase packet pairing)
open Reconcile
open Graph.Measure (Agrees Supported)
open scoped Classical Matrix

variable {κ : Type} {F : Frame κ} {b : Book κ}
    {L L' : Space Direction →ₗ[Direction] Direction} {P : ℕ}
    {O : Multiset Flow.Mark.Leg → Prop} {X Y : Space Direction}


variable [Fintype κ] [DecidableEq κ] (he : F.ends = b.ends)
    (h : Agrees L L' O (2*Endpoint.length F))
    (hf : Fit F) (hp : Flow.Slot.Placement F (1/3)) {w : Flow.Family} {g : Sphere}

include he h hf hp

theorem marked (e : Room.Enclosure F w g)
    (hs : state b L' (dual b L') F w = state b L (dual b L) F w)
    (hx : Same (Endpoint.length F) L L' (state b L (dual b L) F w))
    (i : Fin F.ends.count) (n : ℕ) :
    L' (state b L' (dual b L') F (join w (F.crown i ((w,g),n)))) =
      L (state b L (dual b L) F (join w (F.crown i ((w,g),n)))) := by
  have ht := pass he h hx g n
  rw [crown b L' _ hf hp e,crown b L _ hf hp e,hs,ht.1]
  exact ht.2.tested _ (Endpoint.outer_length F i)

theorem combined (e : Room.Enclosure F w g)
    (hs : state b L' (dual b L') F w = state b L (dual b L) F w)
    (hx : Supported O (state b L (dual b L) F w)) (i : Fin F.ends.count) (n : ℕ) :
    L' (state b L' (dual b L') F (join w (F.crown i ((w,g),n)))) =
      L (state b L (dual b L) F (join w (F.crown i ((w,g),n)))) :=
  marked he h hf hp e hs (previous h hx) i n

theorem empty (hg : ∃ p : ℤ, g.2.val = F.period^p)
    (i : Fin F.ends.count) (n : ℕ) :
    L' (state b L' (dual b L') F (F.crown i ((w,g),n))) =
      L (state b L (dual b L) F (F.crown i ((w,g),n))) := by
  have ha := combined he h hf hp (Flow.Joint.Density.Annulus.vacant_enclosure hg)
    (by rw [state_one b L' _ hf,state_one b L _ hf])
    (by rw [state_one b L _ hf]; exact Measure.supported_one O) i n
  rw [Flow.Joint.Density.Annulus.vacant_join] at ha
  exact ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Restrict
end
