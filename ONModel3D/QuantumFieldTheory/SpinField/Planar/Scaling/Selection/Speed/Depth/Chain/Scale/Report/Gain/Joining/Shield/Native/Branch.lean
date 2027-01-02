module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Append

/-! A single choice of children is evaluated before lifting isolated inputs. The chart contains all earlier frozen positions and the marked root. -/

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

variable (c : Choice m H S T)
    (h : Location m j u r (append L j T) B)
    (p : Sample F u r)

local notation "Id₀" => ContinuousLinearMap.id ℝ (Mass F u)

def branch (η : Wide) (v : Stack.Tape) (x : Row F u r) :=
  read g η h v (put (atoms η p) (j+1) (rows g η Id₀ c x))

theorem branch_test (η : Wide) (v : Stack.Tape)
    (hl : Fresh L (j+1)) (hT : Packet H T) :
    Test (assemble c) (branch g c h p η v) :=
  pull g η Id₀ stable_id hT c ((measured g η h v).test hl _)

theorem branch_graph (hv : Stack.Matches F η v V) (hl : Fresh L (j+1))
    (hT : Packet H T) (w : Samples F u r) :
    ∃ z : Fiber F u r B, branch g c h p η v (points η w) = V z.val ∧
      nodes z.val = siteSet m j L p ∪ nodes (Joint.placed w (Fair.packet g.geometry hT c) a m) := by
  obtain ⟨y,hy,he⟩ := Joint.collect η g w hT c
  obtain ⟨z,hz,hn⟩ := append_read g hv hl hT h p y
  refine ⟨z,?_,hn.trans (congrArg (siteSet m j L p ∪ ·) he)⟩
  exact (((measured g η h v).test hl (atoms η p)).agree _ _ hy).trans hz

theorem singleton_title {i : Site} (hi : ({i} : Finset Site) ∈ assemble c) :
    ∃ X ∈ T, index 0 m i ∈ X := by
  obtain ⟨k,hk⟩ := Turn.Draw.mem_assemble.mp hi
  refine ⟨k.val,k.property,?_⟩
  rw [← Turn.Draw.output_choice c k]
  exact Turn.Draw.mem_output.mpr ⟨_,hk,by
    rw [Turn.Draw.title_singleton _ _ hk]
    exact mem_singleton_self _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
