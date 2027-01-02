module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Seed

/-! Restrict the first launch to its finite active part and identify the same launch in either trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History

open Reference Finset Filter Metric
open Acceleration.Register
open Vacuum (pieces blocks distant)
open Packet (Reading labels packets mem_packets grid seedRegister remaining)
open Turn
open Turn.Draw (Marked)
open Average (branches nextMark remainder)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {m j n N k p ℓ i : ℕ} {H r u δ B c : ℝ} {t α : ℂ}
    {U U' : ℕ → Finset Site} {M W X Y : Finset Site}
    {S D T V P D' : Finset (Finset Site)} {v : Marked}
    {b z z' : Reading}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Packet (central inside contains radius fringe stride visible Guard)
open Precision.Count (Connected)
open Shield.Frontier.Letter (Attached)
open Vacuum (edges hits)

variable {E : ℝ} {d : ℕ}


variable {A : Type} [MeasurableSpace A] {Z Z' : Tilt A}
    {F G : Finset Site → ℂ} {L : ℂ → Finset Site → ℂ}
    {hH : 0 ≤ H}

open Attach (starts)
open Normalize (Restores)

open Translation.Packet (first_near near_norm seed_current grid_hit grid_link)

def initial (S : Finset Site) (hH : 0 ≤ H) (m : ℕ) (M : Finset Site) (i : ℕ) :=
  (starts (grid S hH) (seedRegister m M) S).filter fun W => W.card ≤ i

theorem initial_inside {S : Finset Site} (hM : Packet.inside M B) (hb : (k+1:ℝ)*H ≤ B)
    (hi : i ≤ k) (hw : W ∈ initial S hH m M i) : Packet.inside W (2*B) := by
  obtain ⟨hw,hk⟩ := mem_filter.mp hw
  have hh : Packet.inside ((seedRegister m M).current 0) B := by rwa [seed_current]
  exact fun _ hx => near_norm (first_near hH hw (hk.trans hi) hx) hh hb

theorem initial_subset {S S' : Finset Site} (hM : Packet.inside M B)
    (hb : (k+1:ℝ)*H ≤ B) (hi : i ≤ k) (h : Packet.contains S' (2*B)) :
    initial S hH m M i ⊆ initial S' hH m M i := by
  intro W hw
  have he := (initial_inside hM hb hi hw).subset h
  obtain ⟨hw,hi'⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr he,?_⟩,hi'⟩
  refine Attach.transport (mem_filter.mp hw).2 ?_ ?_
  · exact fun _ hx hh => (grid_hit hH).mpr ⟨he hx,((grid_hit hH).mp hh).2⟩
  exact fun _ _ _ hx hh => (grid_link hH).mpr ⟨he hx,((grid_link hH).mp hh).2⟩

theorem silent_inserted (hw : W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone)
    (hs : ∀ X ⊆ Z.zone, i < X.card → F X = 0) :
    Silent H (remaining Z hH (seedRegister m M) W) (inserted F W) i W.card := by
  intro T ht hi
  have h := seed hw ht
  exact hs _ h.1 (by rwa [h.2])

theorem first_sum (g : Geometry m H r u δ) (U : ℕ → Finset Site) (ℓ : ℕ)
    (M : Finset Site) (hs : ∀ X ⊆ Z.zone, i < X.card → F X = 0) :
    retain m H g.positive.le U ℓ Z M F =
    ∑ W ∈ initial Z.zone g.positive.le m M i,
      sectionSum m H U 0 (Packet.root m M W) (remaining Z g.positive.le (seedRegister m M) W)
        (inserted F W) (ℓ/4) := by
  rw [retain,initial]
  symm
  refine sum_subset (filter_subset ..) fun W hw hn => ?_
  have hi := lt_of_not_ge fun hle => hn (mem_filter.mpr ⟨hw,hle⟩)
  exact (silent_inserted hw hs).value g hi U _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
