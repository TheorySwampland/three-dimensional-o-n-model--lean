module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fair.Cost

/-! After the last nonempty row, empty contractions can be removed without changing the list of frozen positions. -/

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
    {a m j k N : ℕ} {L : Finset SlotIndex} {i h : SlotIndex}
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

def level (L : Finset SlotIndex) := L.sup fun i => i.1-1

theorem le_level (hi : i ∈ L) : i.1 ≤ level L + 1 := by
  have hh : i.1-1 ≤ level L := le_sup (f := fun i : SlotIndex => i.1-1) hi
  omega

theorem level_cost (L : Finset SlotIndex) : level L ≤ Fair.volume L := by
  refine Finset.sup_le fun i hi => ?_
  have hh : i.1 + i.2.card ≤ Fair.volume L :=
    single_le_sum (f := fun k : SlotIndex => k.1 + k.2.card) (fun _ _ => Nat.zero_le _) hi
  omega

theorem level_le (h : Delivered m H U N M₀ L) : level L ≤ N := by
  refine Finset.sup_le fun i hi => ?_
  have hh := (h.valid i hi).1
  omega

theorem previous (h : Delivered m H U (N+1) M₀ L)
    (hl : ∀ i ∈ L, i.1 ≤ N+1) :
    Delivered m H U N M₀ L := by
  obtain ⟨M,K,hr,T,ht,rfl⟩ := h
  have he : T = ∅ := eq_empty_iff_forall_notMem.mpr fun X hX =>
    (Nat.not_succ_le_self _) (hl _ (mem_union_right _ (mem_image_of_mem (Prod.mk (N+2)) hX)))
  subst T
  simp only [append,image_empty,union_empty]
  cases hr with
  | @step j M L v h hv ha =>
    exact ⟨_,_,h,_,mem_packets.mpr ⟨ha,(mem_packets.mp (Fair.branch_packet hv)).2⟩,rfl⟩

theorem restrict (h : Delivered m H U N M₀ L) (hj : j ≤ N)
    (hl : ∀ i ∈ L, i.1 ≤ j+1) : Delivered m H U j M₀ L := by
  induction hj with
  | refl => exact h
  | step hj ih =>
    exact ih (previous h (fun i hi => (hl _ hi).trans (Nat.succ_le_succ hj)))

theorem last (h : Delivered m H U N M₀ L) : Delivered m H U (level L) M₀ L :=
  restrict h (level_le h) fun _ hi => le_level hi

theorem last_read (hv : Stack.Matches F η v V)
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V)
    (h : Delivered m H U N M₀ L)
    (z : Space F u r M₀) (x : View F u r) :
    ∃ M, ∃ hl : Location m (level L) u r (slots M₀ L) M,
      experiment g η N v z L x = read g η hl v (update x (start M₀) z) := by
  obtain ⟨M,hl⟩ := delivered g (last h)
  exact ⟨M,hl,congrFun (full_eq g hv hV hl (level_le h)) _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
