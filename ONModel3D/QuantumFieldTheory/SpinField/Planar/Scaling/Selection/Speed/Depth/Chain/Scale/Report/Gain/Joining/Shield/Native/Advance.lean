module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Occupied

/-! A retained slot follows the original deterministic dilation regardless of which fine representative was chosen for its enclosing parent. -/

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

open Turn.Draw (Marked)

include g

theorem index_bound (x : Site) :
    ‖fine m r x - r • embed (index 0 m x)‖ + (width m:ℝ)⁻¹*u ≤ r*(1/2+δ) := by
  obtain ⟨y,hy,he⟩ := g.geometry.stays
    (Register.singleton_connected g.geometry.positive.le x) (mem_singleton_self x)
  rw [Register.title_singleton,mem_singleton] at hy
  rwa [hy] at he

theorem containment {v : Marked} (hp : Packet H v.1) (M : Finset Site) :
    Contains m u r (M ∪ Register.support v.1) (parent m M v) := by
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · exact ⟨_,mem_union_left _ (mem_image_of_mem _ hx),(index_bound g x).trans g.room⟩
  obtain ⟨X,hX,hx⟩ := Register.mem_support.mp hx
  obtain ⟨y,hy,he⟩ := Turn.Draw.stays v.2 hX g.geometry (hp.connected _ hX) hx
  exact ⟨y,mem_union_right _ (Turn.Draw.subset_output _ _ hX hy),he.trans g.room⟩

theorem route (h : Route m H U M₀ j M L) :
    Location m j u r (slots M₀ L) M := by
  induction h with
  | start => exact initial ..
  | step h hv ha ih =>
    have hp := (mem_packets.mp (Fair.branch_packet hv)).2
    exact (enlarge g ih (mem_packets.mpr ⟨ha,hp⟩)).move (containment g hp _)

theorem delivered (h : Delivered m H U j M₀ L) :
    ∃ M, Location m j u r (slots M₀ L) M := by
  obtain ⟨M,K,hr,T,ht,rfl⟩ := h
  exact ⟨_,enlarge g (route g hr) ht⟩

theorem reach (hj : j ≤ N) (h : Location m j u r L M) :
    ∃ B, Location m N u r L B := by
  induction hj with
  | refl => exact ⟨_,h⟩
  | step _ ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨B.image (index 0 m),hB.move ?_⟩
    exact fun x hx => ⟨_,mem_image_of_mem _ hx,(index_bound g x).trans g.room⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
