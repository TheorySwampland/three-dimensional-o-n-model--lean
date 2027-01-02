module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Restrict.Crown
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Rung
import Mathlib.Tactic.Abel

/-! The zero-step pairing and every longer ladder can be tested with a separate completion of the short-word reader. -/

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
    (hf : Fit F) (hp : Flow.Slot.Placement F (1/3))

include h hf

theorem direct (b : Book κ) (i j : Fin F.ends.count) :
    L' (state b L' (dual b L') F (F.bridge i j 0)) =
      L (state b L (dual b L) F (F.bridge i j 0)) := by
  have hu := (F.topWord_plain i Frame.unit.2).join (F.lowWord_plain j)
  rw [Frame.bridge_zero,state_plain b L' _ hf (hf.pair i j) hu,
    state_plain b L _ hf (hf.pair i j) hu,Flow.Mark.word_join]
  have hv := short h (w := F.lowWord j) (Endpoint.inner_length F j)
  exact hv.tested _ (Endpoint.outer_length F i)

include hp he

theorem step_read {g : Sphere} (hg : ∃ p : ℤ, g.2.val = F.period^p)
    (i j : Fin F.ends.count) (n : ℕ) :
    L' (state b L' (dual b L') F (rung F g i j n)) =
      L (state b L (dual b L) F (rung F g i j n)) := by
  have e := Room.core_enclosure hf hp hg j
  have hu := Pattern.plain (F.ends.inner j) F.ends.unit g
  rw [← rung_state b L' _ hf hp hg i j n,← rung_state b L _ hf hp hg i j n]
  refine marked he h hf hp e ?_ ?_ i n
  · rw [state_plain b L' _ hf e.proper.legal hu,state_plain b L _ hf e.proper.legal hu]
  rw [state_plain b L _ hf e.proper.legal hu]
  exact short h (Endpoint.inner_length F j)

theorem ladder (i j : Fin F.ends.count) (n : ℕ) :
    L' (state b L' (dual b L') F (F.bridge i j n)) =
      L (state b L (dual b L) F (F.bridge i j n)) := by
  cases n with
  | zero => exact direct h hf b i j
  | succ n =>
    exact step_read he h hf hp (g := Frame.unit) ⟨0,(zpow_zero _).symm⟩ i j n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Restrict
end
