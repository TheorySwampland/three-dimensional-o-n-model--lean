module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Socket

/-! Shrinking the isolated entries literally gives the same node set as moving the entire fine graph forward by one lattice period group. -/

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

open Scaling.Selection.Letter.Period.Magnetic.Initial.Window (shrink)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (stack_mem)
open Scaling.Selection.Letter.Period.Magnetic.Placement (stack)
open Acceleration.Cluster (site)

theorem combined_mem (hD : Packet H D) (w : Samples F u r) (b : Item) :
    b ∈ nodes (Stack.combined hD w) ↔ ∃ X ∈ D, b ∈ nodes (w X).val :=
  Joint.stack_sites hD (fun X => (w X).val) b

theorem combined_union (hD : Packet H D) (hT : Packet H T) (h : Packet H (D ∪ T))
    (w : Samples F u r) :
    nodes (Stack.combined h w) =
      nodes (Stack.combined hD w) ∪ nodes (Stack.combined hT w) := by
  ext b
  rw [combined_mem,mem_union,combined_mem,combined_mem]
  simp only [mem_union]
  exact ⟨fun ⟨X,hX,hb⟩ => hX.elim (fun hx => .inl ⟨X,hx,hb⟩) (fun hx => .inr ⟨X,hx,hb⟩),
    fun h' => h'.elim (fun ⟨X,hX,hb⟩ => ⟨X,.inl hX,hb⟩) (fun ⟨X,hX,hb⟩ => ⟨X,.inr hX,hb⟩)⟩

theorem next_nodes (hl : Location m j u r (append L j D) M)
    (hf : Fresh L (j+1)) (hD : Packet H D) (hT : Packet H T) (h : Packet H (D ∪ T))
    (p : Sample F u r) (w : Samples F u r) :
    (siteSet m j (append L j (D ∪ T)) (insertRow p (j+1) w)).image (act (0,step m 1)) =
      siteSet m (j+1) (append L j D) (insertRow p (j+1) w) ∪
        (nodes (Stack.combined hT w)).image (act (0,step m 1)) := by
  rw [← shift_nodes hl,append_nodes m hf h,combined_union hD hT h,
    ← union_assoc,image_union,append_nodes m hf hD]

variable (c : Choice m H S T)
    (h₁ : Location m j u r (append L j D) M)
    (h₂ : Location m (j+1) u r (append (append L j D) (j+1) T) B)
    (h₃ : Location m j u r (append L j (D ∪ assemble c)) Z)
    {γ : ℝ} (b : Slot.Room F u η γ) (hw : (width m:ℝ) = F.ratio.val^(a+n))

include h₁ hw in
theorem literal (hv : Stack.Matches F η v V)
    (hV : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant F V)
    (hf : Fresh L (j+1)) (hf' : Fresh L (j+2)) (hD : Packet H D) (hT : Packet H T)
    (h : Packet H (D ∪ assemble c)) (p : Sample F u r) (w : Samples F u r) :
    branch g c h₂ (insertRow p (j+1) w) η v
        (Joint.change m H (assemble c) (shrink b n) (points η w)) =
      read g η h₃ v (put (atoms η p) (j+1) (points η w)) := by
  rw [Joint.timed_points]
  obtain ⟨z₁,hz₁,hn₁⟩ := branch_graph g c h₂ (insertRow p (j+1) w) hv
    (hf'.append (by omega)) hT (Joint.timed η w b m H (assemble c) n)
  obtain ⟨z₂,hz₂,hn₂⟩ := append_read g hv hf h h₃ p w
  have ht : step m 1 = Slot.scale F (a+n) := by
    refine Subtype.ext ?_
    rw [Slot.scale_val,← hw]
    exact pow_one _
  rw [hz₁,hz₂]
  refine (hV (0,step m 1) _ _ ⟨z₂.property.1,z₂.property.2.1⟩
    ⟨z₁.property.1,z₁.property.2.1⟩ ?_).symm
  rw [hn₁,hn₂,← append_nodes m hf h,next_nodes h₁ hf hD (Fair.packet g.geometry hT c) h p w,
    Joint.timed_graph η w _ b hw,ht]
  exact congrArg (siteSet m (j+1) (append L j D) (insertRow p (j+1) w) ∪ ·)
    (Scaling.Selection.Letter.Period.Magnetic.Initial.Place.nodes
      (0,Slot.scale F (a+n)) (Stack.combined (Fair.packet g.geometry hT c) w)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
