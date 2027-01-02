module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Native.Slot
import Mathlib.Tactic.Linarith

/-! The position and radius of every retained slot are controlled simultaneously. A change of scale preserves the separation even when two titles merge. -/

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

structure Location (m j : ℕ) (u r : ℝ) (L : Finset SlotIndex) (M : Finset Site) : Prop where
  level : ∀ i ∈ L, i.1 ≤ j+1
  inside : ∀ i ∈ L, ∀ x ∈ i.2, ∃ y ∈ M,
    ‖center m j r i x - r • embed y‖ + sizeAt m j u i ≤ u
  apart : ∀ i ∈ L, ∀ h ∈ L, i ≠ h → ∀ x ∈ i.2, ∀ y ∈ h.2,
    sizeAt m j u i + sizeAt m j u h ≤ ‖center m j r i x - center m j r h y‖

theorem initial (m : ℕ) (u r : ℝ) (M₀ : Finset Site) :
    Location m 0 u r (slots M₀ ∅) M₀ := by
  have ht : slots M₀ ∅ = {start M₀} := by simp [slots]
  rw [ht]
  constructor
  · intro i hi
    rw [mem_singleton.mp hi]
    exact Nat.zero_le _
  · intro i hi x hx
    obtain rfl := mem_singleton.mp hi
    exact ⟨x,hx,by simp [center,sizeAt,start_frame,Precision.Circuit.Prune.Display.step]⟩
  intro i hi h hh hn
  exact (hn ((mem_singleton.mp hi).trans (mem_singleton.mp hh).symm)).elim

def Contains (m : ℕ) (u r : ℝ) (M B : Finset Site) : Prop :=
  ∀ x ∈ M, ∃ y ∈ B, ‖fine m r x - r • embed y‖ + (width m:ℝ)⁻¹*u ≤ u

theorem Location.move (hl : Location m j u r L M) (hB : Contains m u r M B) :
    Location m (j+1) u r L B := by
  have hs := (inv_pos.mpr (width_real m)).le
  refine ⟨fun i hi => Nat.le_succ_of_le (hl.level _ hi),?_,?_⟩
  · intro i hi x hx
    obtain ⟨b,hb,h₁⟩ := hl.inside i hi x hx
    obtain ⟨c,hc,h₂⟩ := hB b hb
    refine ⟨c,hc,?_⟩
    rw [next_center (hl.level _ hi),next_size (hl.level _ hi)]
    have he := mul_le_mul_of_nonneg_left h₁ hs
    rw [mul_add,← norm_smul_of_nonneg hs,smul_sub] at he
    unfold Register.fine at h₂
    linarith only [he,h₂,norm_sub_le_norm_sub_add_norm_sub
      ((width m:ℝ)⁻¹ • center m j r i x) ((width m:ℝ)⁻¹ • r • embed b) (r • embed c)]
  intro i hi h hh hn x hx y hy
  rw [next_center (hl.level _ hi),next_center (hl.level _ hh),
    next_size (hl.level _ hi),next_size (hl.level _ hh),
    ← smul_sub,norm_smul_of_nonneg hs,← mul_add]
  exact mul_le_mul_of_nonneg_left (hl.apart _ hi _ hh hn _ hx _ hy) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Frozen.Native
end
