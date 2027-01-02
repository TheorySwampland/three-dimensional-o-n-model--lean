module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Aligned

/-! Use the measured exponential estimate only for occupied sets in the common central region. -/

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

def Close (B E : ℝ) (F G : Finset Site → ℂ) (i : ℕ) :=
  ∀ X : Finset Site, X.card ≤ i → Packet.inside X B → ‖F X-G X‖ ≤ E

theorem Close.insert (he : Close E c F G i)
    (hw : W ∈ initial Z.zone hH m M i) (hw' : W ∈ initial Z'.zone hH m M i)
    (hW : Packet.inside W E) (hs : ∀ X ⊆ Z.zone, i < X.card → F X = 0)
    (hs' : ∀ X ⊆ Z'.zone, i < X.card → G X = 0) :
    Compared H E c (remaining Z hH (seedRegister m M) W)
      (remaining Z' hH (seedRegister m M) W) (inserted F W) (inserted G W) i W.card := by
  have hw₀ := (mem_filter.mp hw).1
  refine ⟨silent_inserted hw₀ hs,silent_inserted (mem_filter.mp hw').1 hs',?_⟩
  intro T ht hT hT'
  refine he _ ((seed hw₀ ht).2.trans_le hT) ?_
  exact fun _ hx => (mem_union.mp hx).elim (hW _) (hT' _)

theorem first_error (g : Geometry m H r u δ) (hi : i ≤ k) (hE : 0 ≤ E)
    (he : Close (Packet.central m N 1) E F G i)
    (hs : ∀ X ⊆ Z.zone, i < X.card → F X = 0)
    (hs' : ∀ X ⊆ Z'.zone, i < X.card → G X = 0)
    (hM : Packet.inside M B) (hp : M.card ≤ p)
    (hb : (k+1:ℝ)*H ≤ B) (h₀ : 2*B ≤ Packet.central m N 1)
    (hu : U 1 = Z.zone) (hu' : U' 1 = Z'.zone)
    (hU : Guard m H N k B U 1 n) (hU' : Guard m H N k B U' 1 n)
    (hw : W ∈ initial Z.zone g.positive.le m M i)
    (hw' : W ∈ initial Z'.zone g.positive.le m M i) :
    ‖sectionSum m H U 0 (Packet.root m M W) (remaining Z g.positive.le (seedRegister m M) W)
        (inserted F W) n -
      sectionSum m H U' 0 (Packet.root m M W) (remaining Z' g.positive.le (seedRegister m M) W)
        (inserted G W) n‖ ≤ loss m H (p+k) k ^ n * E := by
  have hW : Packet.inside W (Packet.central m N 1) := fun _ hx => (initial_inside hM hb hi hw _ hx).trans h₀
  have h := he.insert hw hw' hW hs hs'
  have hR : Packet.inside ((seedRegister m M).current 0) B := by rwa [seed_current]
  obtain ⟨hw,hh⟩ := mem_filter.mp hw
  have hroot := Packet.root_inside g hR hb
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hU.1.large) hw (hh.trans hi)
  rw [seed_current] at hroot
  refine h.iterate g hi hE hh hroot ?_ hU hU' ?_
  · have hcard : (Packet.root m M W).card ≤ M.card + W.card :=
      card_image_le.trans (card_union_le _ _)
    omega
  intro hn
  apply start_common g.positive.le
  · rw [← hu]
    exact (hU.2.2.2 1 le_rfl (by omega)).1
  rw [← hu']
  exact (hU'.2.2.2 1 le_rfl (by omega)).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
