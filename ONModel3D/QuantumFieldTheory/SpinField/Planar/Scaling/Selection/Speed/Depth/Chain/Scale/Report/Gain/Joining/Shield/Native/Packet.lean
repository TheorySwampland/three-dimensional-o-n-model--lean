module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Location
import Mathlib.Tactic.Linarith

/-! Each newly retained packet is separated from every earlier slot, with the full radius of the original measurement. -/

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

open Stress.Fixed.Construction.Mesh.Height (embed_norm)

include g in
theorem gap {x y : Site} (hd : H < ‖x-y‖) :
    u+u ≤ ‖r • embed x - r • embed y‖ := by
  rw [← smul_sub,← map_sub,norm_smul_of_nonneg g.geometry.step.le,embed_norm,← two_mul]
  exact g.geometry.margin.trans (mul_le_mul_of_nonneg_left hd.le g.geometry.step.le)

variable (hl : Location m j u r (slots M₀ L) M)
    (ht : T ∈ packets H (outside H B M))

include g hl ht

theorem apart_old {X : Finset Site} (hi : i ∈ slots M₀ L) (hX : X ∈ T)
    {x y : Site} (hx : x ∈ i.2) (hy : y ∈ X) :
    sizeAt m j u i + u ≤ ‖center m j r i x - r • embed y‖ := by
  obtain ⟨z,hz,he⟩ := hl.inside i hi _ hx
  have ha := (mem_filter.mp ((mem_packets.mp ht).1 hX)).2
  have hd := gap g ((Register.apart_iff g.geometry.positive.le).mp ha y hy z hz)
  rw [norm_sub_rev] at hd
  have hh := norm_sub_le_norm_sub_add_norm_sub (r • embed z) (center m j r i x) (r • embed y)
  rw [norm_sub_rev (r • embed z) (center m j r i x)] at hh
  linarith only [he,hd,hh]

theorem enlarge :
    Location m j u r (slots M₀ (append L j T)) (M ∪ Register.support T) := by
  constructor
  · intro i hi
    rcases mem_append.mp hi with hi|⟨X,_,rfl⟩
    · exact hl.level _ hi
    exact le_rfl
  · intro i hi
    rcases mem_append.mp hi with hi|⟨X,hX,rfl⟩
    · intro x hx
      obtain ⟨z,hz,he⟩ := hl.inside _ hi x hx
      exact ⟨z,mem_union_left _ hz,he⟩
    intro x hx
    exact ⟨x,mem_union_right _ (Register.subset_support hX hx),
      by simp [center,sizeAt,last_frame]⟩
  intro i hi h hh hn
  rcases mem_append.mp hi with hi|⟨X,hX,rfl⟩ <;>
    rcases mem_append.mp hh with hh|⟨Y,hY,rfl⟩
  · exact hl.apart i hi h hh hn
  · intro x hx y hy
    simpa only [center,sizeAt,last_frame,one_mul,one_smul] using apart_old g hl ht hi hY hx hy
  · intro x hx y hy
    rw [add_comm,norm_sub_rev]
    simpa only [center,sizeAt,last_frame,one_mul,one_smul] using apart_old g hl ht hh hX hy hx
  intro x hx y hy
  have hne : X ≠ Y := fun e => hn (congrArg (Prod.mk (j+1)) e)
  simpa only [center,sizeAt,last_frame,one_mul,one_smul] using
    gap g ((mem_packets.mp ht).2.apart X hX Y hY hne x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
