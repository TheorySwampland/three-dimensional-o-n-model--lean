module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Board

/-! Identify the observation of a single nonempty row by testing the initial slot and the entire packet separately. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space Fiber)
open Acceleration.Register (Packet fine width_real)
open Acceleration.Cluster (Scheme)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (index width)
open Fair (SlotIndex append)
open Direct (Route Delivered parent)
open Translation.Packet (outside packets mem_packets)
open Precision.Circuit.Prune.Display (step)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m j k N₀ : ℕ} {L : Finset SlotIndex} {i h : SlotIndex}
    {M₀ M B Z : Finset Site} {U : ℕ → Finset Site} {T : Finset (Finset Site)}
    (g : Scheme F u r H δ m a)

open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Valid act)
open Translation.Reversal.Direct
open Network.Flow.Mark.Tree (nodes mem_nodes)
open Function (update update_self update_of_ne)
open Turn.Draw (Choice assemble)
open Slot (Mass)
open Filter
open scoped Topology

variable {η : Wide} {v : Stack.Tape} {V : Flow.Family → ℝ}
    {S D : Finset (Finset Site)} {n : ℕ}
    {P : Slot.Mass F u →L[ℝ] Slot.Mass F u}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

open Translation.Reversal

variable (ht : T ∈ packets H (outside H B M₀))
    (hv : Stack.Matches F η v V)
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V)

theorem no_first (M₀ : Finset Site) : Fresh (slots M₀ ∅) (0+1) := by
  intro i hi
  obtain rfl : i = start M₀ := by simpa only [slots,mem_insert,notMem_empty,or_false] using hi
  exact Nat.zero_ne_one

include hv hV in
theorem first_put (hl : Location m 0 u r (append (slots M₀ ∅) 0 T) (M₀ ∪ Register.support T))
    (x : View F u r) (z : Space F u r M₀) (y : Row F u r) :
    read g η hl v (put (update x (start M₀) z) 1 y) = entry g ht η v z y := by
  have hm := measured g η hl v
  have hf := no_first M₀
  let Q := (N.eval _).flip (Stack.project g η (M₀ ∪ Register.support T) v)
  have hQ : Tested Q := ⟨_,fun _ => rfl⟩
  have h₁ := (hm.hold hf y).tested x (start M₀) (mem_insert_self ..)
  have h₂ := Origin.tested_left (room g ht) η hQ (Stack.product g η (mem_packets.mp ht).2 y)
  refine congrFun (point_ext η h₁ h₂ ?_) z
  intro b
  let p : Sample F u r := update (fun i : SlotIndex => Support.unit F u r i.2) (start M₀) b
  have he : p (start M₀) = b := update_self ..
  have hh := (hm.hold hf y).agree
    (update x (start M₀) (Support.point η b)) (atoms η p) (by
      intro i hi
      obtain rfl : i = start M₀ := by simpa only [slots,mem_insert,notMem_empty,or_false] using hi
      rw [update_self,atoms,he])
  refine hh.trans (congrFun (Test.ext η (hm.test hf (atoms η p))
    (entry_test g ht η v (Support.point η b)).test ?_) y)
  intro w
  obtain ⟨c,hc,h₃⟩ := append_read g hv hf (mem_packets.mp ht).2 hl p w
  obtain ⟨d,hd,h₄⟩ := entry_points g ht hv b w
  rw [hc,hd]
  exact Joint.same_nodes hV ⟨c.property.1,c.property.2.1⟩ ⟨d.property.1,d.property.2.1⟩
    (by rw [h₃,h₄,start_nodes,he])

include hv hV in
theorem first (j : ℕ) (z : Space F u r M₀) (x : View F u r) :
    experiment g η j v z (append ∅ 0 T) x =
      N.eval _ ((room g ht).glue η z (Stack.product g η (mem_packets.mp ht).2 (fun Y => x (1,Y))))
        (Stack.project g η (M₀ ∪ Register.support T) v) := by
  have hl := enlarge g (initial m u r M₀) ht
  rw [append_slots] at hl
  rw [experiment,append_slots,full_eq g hv hV hl (Nat.zero_le _)]
  refine Eq.trans ((measured g η hl v).agree _ _ ?_) (first_put g ht hv hV hl x z (fun Y => x (1,Y)))
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · rw [put_other _ _ _ (no_first M₀ i hi)]
  obtain ⟨Y,_,rfl⟩ := mem_image.mp hi
  rw [put_self]
  exact update_of_ne (show (0+1,Y) ≠ start M₀ by simp [start]) _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
