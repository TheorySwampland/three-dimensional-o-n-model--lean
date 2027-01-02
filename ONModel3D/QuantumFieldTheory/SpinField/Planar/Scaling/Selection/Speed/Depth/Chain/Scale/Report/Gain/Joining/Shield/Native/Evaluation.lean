module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Tuple

/-! Recover the complete signed measurement from a single table of pointwise observations. There is no density assumption on the initial measure. -/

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

variable (e : Fin L.card ≃ ↥L) (hi : start M₀ ∉ L)
    (T₁ : Table.Map (Pack F u r M₀ e))
    {f : View F u r → ℝ}
    (hf : Indexed (slots M₀ L) f) (η : Wide)
    (ht : ∀ p : Sample F u r, f (atoms η p) =
      (∏ i ∈ slots M₀ L, charge η p i) * T₁ (coordinates e M₀ p))

include hi hf ht

theorem at_point (p : Sample F u r) (b : Fiber F u r M₀) :
    f (update (atoms η p) (start M₀) (Support.point η b)) =
      observation e (Support.point η b) T₁ (atoms η p) := by
  let q : Sample F u r := update p (start M₀) b
  have he : q (start M₀) = b := update_self ..
  have hn : ∀ i ∈ L, q i = p i := fun _ h =>
    update_of_ne (ne_of_mem_of_not_mem h hi) _ _
  refine (hf.agree _ (atoms η q) ?_).trans ?_
  · intro i h
    rcases mem_insert.mp h with rfl|h
    · erw [update_self,atoms,he]
    erw [update_of_ne (ne_of_mem_of_not_mem h hi)]
    rw [atoms,atoms,hn _ h]
  refine (ht q).trans ((observation_point e T₁ hi η q).symm.trans ?_)
  erw [he]
  exact (observation_right e (Support.point η b) T₁).agree _ _ (fun i h => by rw [atoms,atoms,hn _ h])

theorem evaluate (z : Space F u r M₀) (x : View F u r) :
    f (update x (start M₀) z) = N.eval _ (N.product z (tuple e x)) T₁ := by
  have h₀ := hf.tested x (start M₀) (mem_insert_self ..)
  refine congrFun (point_ext η h₀ (observation_left e T₁ x) ?_) z
  intro b
  have hl := pin hi hf (Support.point η b)
  refine congrFun (Indexed.ext η hl (observation_right e (Support.point η b) T₁) ?_) x
  exact fun p => at_point e hi T₁ hf η ht p b

end Collection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
