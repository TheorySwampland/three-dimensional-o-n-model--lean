module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Last
import Mathlib.Tactic.Linarith

/-! A single cloud carries all initial and frozen input sites. The increase depends only on the marked support and the total degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open Spherical.Atlas.Gap.Branch (Window)
open Seed.Cap.Occupied.History (Cloud)
open Seed.Cap.Occupied.History.Cloud (Growth tax grow tax_nonneg)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open scoped Classical

variable {m j N : ℕ} {H r u δ K : ℝ} {S W X Y M : Finset Site}
    {w : Window m} {a b : Cloud}

set_option maxHeartbeats 1100000

open Network.Flow (Frame)
open Acceleration.Cluster (Scheme)
open Fair (SlotIndex degree)
open Translation.Attach (starts)
open Translation.Packet (grid seedRegister)
open Translation.Reversal.Direct (domain)

variable {κ : Type} {F : Frame κ} {l : ℕ} (g : Scheme F u r H δ m l)
    {L : Finset SlotIndex}

include g in
theorem Delivered.attach (h : Delivered m H (domain m N) N (S ∪ W) L)
    (hs : W ∈ starts (grid (domain m N 1) g.geometry.positive.le)
      (seedRegister m S) (domain m N 1))
    (h₀ : w.Marks a 0 S) (ht : ∃ z ∈ box 1, w.Guard a N {z})
    (hk : 1 ≤ K) (hH : 32*H+32 ≤ K) (hb : 64*(width m:ℝ) ≤ K) (hf : 96 ≤ K) :
    ∃ b, Growth a b (((W.card:ℝ)+2*degree L)*tax K) ∧
      w.Marks b 0 (S ∪ W) ∧ Holds w b L := by
  obtain ⟨c,hc,hm⟩ := mark_network h₀ (seed_linked _ hs) hk hH
  obtain ⟨z,hz,hz'⟩ := ht
  obtain ⟨b,he,hl⟩ := h.cloud g hm.guard ⟨z,hz,hz'.preserve hc⟩ hk hH hb hf
  exact ⟨b,by rw [add_mul]; exact hc.trans he,hm.preserve he,hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
