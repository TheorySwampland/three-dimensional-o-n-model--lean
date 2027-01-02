module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Terminal.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Direct.Route
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Places
import Mathlib.Tactic.Linarith

/-! Keep the actual representatives of each marked branch and pay for both its output and the original occupied sites. -/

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
open Acceleration.Register (size support subset_support)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (attached_linked output_bound)
open Translation.Packet (mem_packets)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output)
open Fair (SlotIndex append)

variable {κ : Type} {F : Frame κ} {l : ℕ} (g : Scheme F u r H δ m l)
    {V : Finset (Finset Site)} {v : Marked}
    {L : Finset SlotIndex}

def Holds (w : Window m) (a : Cloud) (L : Finset SlotIndex) :=
  ∀ i ∈ L, w.Marks a (i.1-1) i.2

theorem Holds.preserve {d : ℝ} (h : Holds w a L) (hg : Growth a b d) :
    Holds w b L := fun i hi => (h i hi).preserve hg

theorem Holds.next (h : Holds w a L) (hv : w.Marks a j (Acceleration.Register.support V)) :
    Holds w a (append L j V) := by
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact h _ hi
  obtain ⟨X,hX,rfl⟩ := mem_image.mp hi
  exact fun x hx => hv x (Acceleration.Register.subset_support hX hx)

include g in
theorem mark_step (h : w.Guard a j M)
    (hv : v ∈ branches m H V (M.image (index 0 m)))
    (hk : 1 ≤ K) (hH : 32*H+32 ≤ K) (hb : 64*(width m:ℝ) ≤ K) :
    ∃ b, Growth a b ((2*(size v.1:ℝ))*tax K) ∧
      w.Guard b (j+1) (parent m M v) ∧ w.Marks b j (Acceleration.Register.support v.1) := by
  have hp := (mem_packets.mp (Fair.branch_packet hv)).2
  have hu := h.up (by linarith only [g.geometry.broad])
  have he := attached_linked g.geometry (mem_filter.mp hv).1 hp
  obtain ⟨c,hs,ho⟩ := hu.network he hk hH
  have hy : Precision.Circuit.Rebase.Inside m r δ (Acceleration.Register.support v.1) (parent m M v) := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := Precision.Circuit.places g hp Subset.rfl v.2 x hx
    exact ⟨y,mem_union_right _ hy,
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left g.room
        (inv_pos.mpr (Acceleration.Register.width_real m)).le)).trans hd⟩
  obtain ⟨b,hb',hm⟩ := ho.fill g.geometry hy hk hb
  refine ⟨b,(hs.trans hb').raise ?_,ho.preserve hb',hm⟩
  rw [← add_mul,hp.support_card,two_mul]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr (output_bound g.geometry hp)) le_rfl) (tax_nonneg hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
