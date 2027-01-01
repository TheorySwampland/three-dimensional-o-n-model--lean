module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint.Change

/-! An arbitrary frozen observation compatible with remote readings may replace all its isolated inputs simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint

open Finset Filter Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Register (Packet Isolated anchor)
open Acceleration.Cluster (Scheme site castMap)
open Shield.Final.Frozen (Row points)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Function (update_self update_of_ne)
open Slot (Mass)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ} {a m n : ℕ}
    {X Y : Finset Site} {D S T : Finset (Finset Site)} {i : Site}
    (η : Wide) {f : Row F u r → ℝ}

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000

open Shield.Final.Frozen (returnAt at_anchor Stable stable_reindex)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (shrink)
open Network.Eliminate (low)

def Exposed (F : Frame κ) (m : ℕ) (H : ℝ) (D : Finset (Finset Site))
    (η : Wide) (V : Flow.Family → ℝ) (f : Row F u r → ℝ) : Prop :=
  ∀ i, ({i} : Finset Site) ∈ D → Isolated m H D {i} → ∀ w,
    ∃ O : Flow.Family, Mark.Book.Remote F O ∧ ∃ c : ℝ, ∀ p,
      f (Function.update (points η w) {i} (place F u r i (Slot.point η p))) = c * V (Flow.join O p.val)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η}
    {X₀ : Calibration.High.Supply κ Q Δ p d u η}
    {v : Table.Map X₀.F.Tone} {k : Row X₀.F u r → ℝ}

theorem Sockets.all (hs : Sockets X₀ v) (hk : Shield.Final.Frozen.Test T k)
    (he : Exposed X₀.F m H D η
      (Flow.value X₀.F.cost X₀.F.period_pos (X₀.F.put X₀.o η.width v) η.width) k)
    (n : ℕ) (x : Row X₀.F u r) :
    k (change m H D (X₀.arc n v) x) = k (change m H D (shrink X₀.h n) x) := by
  refine Joint.swap η hk _ _ (fun X hX w => ?_)
  by_cases hi : X ∈ D ∧ Isolated m H D X
  · obtain ⟨i,rfl⟩ := card_eq_one.mp hi.2.1
    obtain ⟨O,hO,c,hc⟩ := he i hi.1 hi.2 w
    rw [changed hi.1 hi.2,changed hi.1 hi.2]
    exact hs.replace hO (tested_place hk hX _) hc n _
  rw [change,dite_eq_right hi,change,dite_eq_right hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Joint
end
