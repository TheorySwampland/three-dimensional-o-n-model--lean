module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.History

/-! A record splits into a marked first slot and the remaining finite array. Padding the complement leaves every requested coordinate unchanged. -/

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
    {a m j k N₀ : ℕ} {L : Finset SlotIndex}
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

namespace Collection

abbrev Tail (F : Frame κ) (u r : ℝ) (e : Fin L.card ≃ ↥L) :=
  ∀ k, Fiber F u r (e k).val.2

abbrev Pack (F : Frame κ) (u r : ℝ) (M₀ : Finset Site) (e : Fin L.card ≃ ↥L) :=
  Fiber F u r M₀ × Tail F u r e

variable (e : Fin L.card ≃ ↥L) (hi : start M₀ ∉ L)

def coordinates (M₀ : Finset Site) (p : Sample F u r) : Pack F u r M₀ e :=
  (p (start M₀),fun k => p (e k).val)

def padding (y : Tail F u r e) : Sample F u r :=
  fun i => if h : i ∈ L then
    Equiv.piCongrLeft (fun j : ↥L => Fiber F u r j.val.2) e y ⟨i,h⟩
    else Support.unit F u r i.2

theorem padding_at (y : Tail F u r e) (k : Fin L.card) :
    padding e y (e k).val = y k := by
  rw [padding,dite_eq_left (e k).property]
  exact Equiv.piCongrLeft_apply_apply (fun j : ↥L => Fiber F u r j.val.2) e y k

def restore (y : Pack F u r M₀ e) : Sample F u r :=
  update (padding e y.2) (start M₀) y.1

theorem at_start (y : Pack F u r M₀ e) : restore e y (start M₀) = y.1 :=
  update_self ..

include hi in
theorem at_slot (y : Pack F u r M₀ e) (k : Fin L.card) :
    restore e y (e k).val = y.2 k := by
  have hn := ne_of_mem_of_not_mem (e k).property hi
  erw [restore,update_of_ne hn]
  exact padding_at e _ _

include hi in
theorem projected (p : Sample F u r) (i : SlotIndex) (h : i ∈ slots M₀ L) :
    restore e (coordinates e M₀ p) i = p i := by
  rcases mem_insert.mp h with rfl|h
  · exact at_start e _
  obtain ⟨k,hk⟩ := e.surjective ⟨i,h⟩
  have he : (e k).val = i := congrArg Subtype.val hk
  subst i
  exact at_slot e hi _ k

include hi in
theorem measurable_at (i : SlotIndex) (h : i ∈ slots M₀ L) :
    Measurable (fun y : Pack F u r M₀ e => restore e y i) := by
  rcases mem_insert.mp h with rfl|h
  · simp only [at_start]
    exact measurable_fst
  obtain ⟨k,hk⟩ := e.surjective ⟨i,h⟩
  have he : (e k).val = i := congrArg Subtype.val hk
  subst i
  simp only [at_slot e hi _ k]
  exact (measurable_pi_apply k).comp measurable_snd

def charge (η : Wide) (p : Sample F u r) (i : SlotIndex) :=
  Slot.price F η.val (p i).val

include hi in
theorem total (η : Wide) (p : Sample F u r) :
    ∏ i ∈ slots M₀ L, charge η p i =
      Slot.price F η.val (p (start M₀)).val * ∏ k, Slot.price F η.val (p (e k).val).val := by
  change _ = charge η p (start M₀) * ∏ k, charge η p (e k).val
  rw [slots,prod_insert hi,e.prod_comp (fun i => charge η p i.val)]
  exact congrArg (charge η p (start M₀) * ·) (prod_attach L (charge η p)).symm

end Collection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
