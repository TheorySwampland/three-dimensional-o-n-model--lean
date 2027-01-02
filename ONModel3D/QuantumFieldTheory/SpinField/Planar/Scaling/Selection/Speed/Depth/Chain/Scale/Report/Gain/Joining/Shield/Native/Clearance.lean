module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Branch
import Mathlib.Tactic.Linarith

/-! An isolated child is disjoint from all previous records, including the marked root, throughout the full exterior test. -/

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
    {a m j k N : ℕ} {L : Finset SlotIndex}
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

open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Clear)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)

include g

theorem previous_clear {z i : Site} (hu : 1/3 ≤ u) (hd : H < ‖index 0 m i-z‖)
    {b : Item} (hb : ‖b.center - r • embed z‖ + F.protect * b.last F.ratio.val < u) :
    Clear F (Joint.frame F r a m i) b := by
  have hs : (Slot.scale F a).val ≤ r*δ := by
    linarith only [g.narrow,mul_le_mul_of_nonneg_left hu (Slot.scale F a).property.le,
      mul_pos g.geometry.step g.geometry.slack]
  have hw := mul_nonneg (inv_pos.mpr (width_real m)).le g.geometry.radius
  have hd' : r*H ≤ ‖r • embed (index 0 m i) - r • embed z‖ := by
    rw [← smul_sub,← map_sub,norm_smul_of_nonneg g.geometry.step.le,embed_norm]
    exact mul_le_mul_of_nonneg_left hd.le g.geometry.step.le
  have h₁ := norm_sub_le_norm_sub_add_norm_sub
    (r • embed (index 0 m i)) (fine m r i) (r • embed z)
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (fine m r i) b.center (r • embed z)
  rw [norm_sub_rev (r • embed (index 0 m i)) (fine m r i)] at h₁
  rw [norm_sub_rev (fine m r i) b.center] at h₂
  left
  change (Slot.scale F a).val + _ < QFTInfra.Foundation.radius (b.center - fine m r i)
  refine lt_of_lt_of_le ?_ (Current.Multiple.norm_le_radius _)
  linarith only [h₁,h₂,hb,hs,hw,hd',index_bound g i,g.geometry.margin,
    mul_le_mul_of_nonneg_left g.geometry.range g.geometry.step.le,
    mul_le_mul_of_nonneg_left g.geometry.thin g.geometry.step.le,g.geometry.step]

theorem frozen_clear (c : Choice m H S T) (hu : 1/3 ≤ u)
    (hl : Location m j u r L M) (hT : T ∈ packets H (outside H Z M))
    {i : Site} (hi : ({i} : Finset Site) ∈ assemble c) (p : Sample F u r)
    {b : Item} (hb : b ∈ siteSet m j L p) :
    Clear F (Joint.frame F r a m i) b := by
  obtain ⟨X,hX,he⟩ := singleton_title c hi
  have ha := (mem_filter.mp ((mem_packets.mp hT).1 hX)).2
  rw [← graph_nodes g hl p] at hb
  obtain ⟨k,rfl⟩ := mem_nodes.mp hb
  obtain ⟨z,hz,hb⟩ := (graph g hl p).property.2.2 k
  exact previous_clear g hu ((Register.apart_iff g.geometry.positive.le).mp ha _ he _ hz) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
