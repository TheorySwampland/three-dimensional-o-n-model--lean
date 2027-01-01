module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Slots

/-! Record the physical slots retained by the direct transfer, independently of their values and of the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct

open Finset
open scoped Classical
open Fair (SlotIndex append Valid degree payment)
open Acceleration.Register (Geometry size support)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (Reading packets mem_packets labels outside restore)
open Translation.Reversal (feeAt)
open Translation.Reversal.Average (branches)
open Turn.Draw (Marked output Choice assemble)

variable {m j N : ℕ} {r u δ H C K : ℝ} {t : ℂ}
    {U : ℕ → Finset Site} {M₀ M : Finset Site}
    {T : Finset (Finset Site)} {v : Marked} {b b₀ : Reading}
    {J : Finset SlotIndex → ℂ} {L : Finset SlotIndex}

def parent (m : ℕ) (M : Finset Site) (v : Marked) :=
  M.image (index 0 m) ∪ output m v.2

inductive Route (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (M₀ : Finset Site) :
    ℕ → Finset Site → Finset SlotIndex → Prop
  | start : Route m H U M₀ 0 M₀ ∅
  | step {j : ℕ} {M : Finset Site} {L : Finset SlotIndex} {v : Marked}
      (h : Route m H U M₀ j M L)
      (hv : v ∈ branches m H (labels H U (j+1)) (M.image (index 0 m)))
      (ha : v.1 ⊆ outside H (U (j+1)) M) :
      Route m H U M₀ (j+1) (parent m M v) (append L j v.1)

theorem Route.valid (h : Route m H U M₀ j M L) : Valid H U j L := by
  induction h with
  | start => exact fun _ h => (notMem_empty _ h).elim
  | step _ hv _ ih => exact ih.next (mem_packets.mp (Fair.branch_packet hv)).1

theorem Route.complete (h : Route m H U M₀ j M L) : Fair.Complete H L := by
  induction h with
  | start => exact fun _ h => (notMem_empty _ h).elim
  | step _ hv _ ih => exact ih.next (mem_packets.mp (Fair.branch_packet hv)).2 _

def Delivered (m : ℕ) (H : ℝ) (U : ℕ → Finset Site) (N : ℕ) (M₀ : Finset Site)
    (L : Finset SlotIndex) :=
  ∃ M K, Route m H U M₀ N M K ∧
    ∃ T ∈ packets H (outside H (U (N+1)) M), L = append K N T

theorem Delivered.valid (h : Delivered m H U N M₀ L) : Valid H U (N+1) L := by
  obtain ⟨_,_,hh,T,hT,rfl⟩ := h
  exact hh.valid.next ((mem_packets.mp hT).1.trans (Translation.Packet.outside_subset ..))

theorem Delivered.complete (h : Delivered m H U N M₀ L) : Fair.Complete H L := by
  obtain ⟨_,_,hh,T,hT,rfl⟩ := h
  exact hh.complete.next (mem_packets.mp hT).2 N

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Direct
end
