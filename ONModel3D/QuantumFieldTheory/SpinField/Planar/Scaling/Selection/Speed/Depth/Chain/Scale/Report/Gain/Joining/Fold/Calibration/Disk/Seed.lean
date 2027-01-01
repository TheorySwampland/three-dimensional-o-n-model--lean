module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Disk.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Launch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Initial

/-! Read the selected prefix from the original marked table before removing the support powers. -/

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

variable {A : Type} [MeasurableSpace A] {Z Z' : Tilt A}
    {F G : Finset Site → ℂ} {L : ℂ → Finset Site → ℂ}
    {hH : 0 ≤ H}

open Attach (starts)
open Normalize (Restores)

def retain (m : ℕ) (H : ℝ) (hH : 0 ≤ H) (U : ℕ → Finset Site) (ℓ : ℕ)
    (Z : Tilt A) (M : Finset Site) (F : Finset Site → ℂ) :=
  ∑ W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone,
    sectionSum m H U 0 (Packet.root m M W) (remaining Z hH (seedRegister m M) W)
      (inserted F W) (ℓ/4)

theorem seed (hw : W ∈ starts (grid Z.zone hH) (seedRegister m M) Z.zone)
    (ht : T ∈ packets H (remaining Z hH (seedRegister m M) W)) :
    W ∪ support T ⊆ Z.zone ∧ (W ∪ support T).card = W.card + size T := by
  have hr : support T ⊆ Attach.remote Z (grid Z.zone hH) ((seedRegister m M).current 0) W := by
    intro x hx
    obtain ⟨X,hX,hx⟩ := mem_support.mp hx
    exact mem_powerset.mp (mem_filter.mp ((mem_packets.mp ht).1 hX)).1 hx
  have hd := Joining.Precision.Partition.free_disjoint hr
  exact ⟨union_subset (mem_powerset.mp (mem_filter.mp hw).1)
    (fun _ h => ((Packet.remote_iff hH).mp (hr h)).1),
    (card_union_of_disjoint hd).trans (by rw [(mem_packets.mp ht).2.support_card])⟩

theorem retain_eq (g : Geometry m H r u δ) (h : Restores Z.zone t L F)
    (U : ℕ → Finset Site) (ℓ : ℕ) (M : Finset Site) :
    retain m H g.positive.le U ℓ Z M (L t) = kept m H g.positive.le U ℓ Z M F t := by
  rw [retain,kept]
  refine sum_congr rfl fun W hw => ?_
  have h₀ : Restored H (remaining Z g.positive.le (seedRegister m M) W)
      (t^W.card) t (inserted (L t) W) (inserted F W) := by
    intro T ht
    obtain ⟨h₁,h₂⟩ := seed hw ht
    rw [inserted,inserted,h _ h₁,h₂,pow_add]
  exact h₀.value g U _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.History
end
