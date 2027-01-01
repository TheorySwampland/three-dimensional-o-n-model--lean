module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Zone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Layout

/-! The original conditional charge, the moving stages and the receiver
are represented together in the final cap chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Stack.Portal (Rigid place)
open Refined.Stack (Local stage probe)
open scoped Pointwise RealInnerProductSpace

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z y : ℂ}
    {A B : Set ℂ}

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

local notation "𝓜" => planeNet G.net

namespace Packet

variable (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
include h

theorem draw_stage_open (hr : r ∈ widths) (hw : w ∈ widths) (j : ℝ) :
    IsOpen (draw θ Q w r (stage g r b U j)) :=
  h.draw_open hr hw ((Stack.stage_sub ..).trans subset_union_left) (Stack.stage_open g r b U j)

theorem draw_probe_open (hr : r ∈ widths) (hw : w ∈ widths) :
    IsOpen (draw θ Q w r (probe g r b U)) :=
  h.draw_open hr hw subset_union_right (Stack.probe_open g r b U)

theorem draw_stage_seam (hr : r ∈ widths) (hw : w ∈ widths) (j : ℝ)
    (hm : Seamless 𝓜) (hg : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ) :
    Cell.Seam 𝓜 (frontier (draw θ Q w r (stage g r b U j))) := by
  have ho := orbit_pos (z := (θ,r)) ⟨h.tilt,hr⟩
  have hs := h.draw_safe hr hw ((Stack.stage_sub g r b U j).trans subset_union_left)
  refine hs.seam ((Stack.stage_open g r b U j).smul₀ ho.ne')
    (((Stack.last_bounded g r b U).subset (Stack.stage_sub ..)).smul₀ _) hm hg hl
    (Stack.seam_expand ho ?_)
  rw [inv_smul_smul₀ ho.ne']
  exact Stack.stage_seam hm hg (Stack.sites h.move h.wide hr) ho j h.active h.lower.le

theorem draw_path (hr : r ∈ widths) (hw : w ∈ widths)
    (hl : Stack.Rigid.Law G ξ) (τ : ℝ) :
    Sector.path G (ξ τ) θ g b U s t r = Stack.take 𝓜 (ξ τ)
      (draw θ Q w r (stage g r b U s)) (draw θ Q w r (stage g r b U t))
      (draw θ Q w r (probe g r b U)) := by
  let o := orbit (θ,r)
  have ho : 0 < o := orbit_pos (z := (θ,r)) ⟨h.tilt,hr⟩
  have hu (j : ℝ) : Bornology.IsBounded (o • stage g r b U j) :=
    ((Stack.last_bounded g r b U).subset (Stack.stage_sub ..)).smul₀ o
  have hz : Bornology.IsBounded (o • probe g r b U) :=
    (isBounded_ball.subset sdiff_subset).smul₀ o
  refine hl τ ((Q r).trans (Stack.Guide.turn w)) (o • stage g r b U s)
    (o • stage g r b U t) (o • probe g r b U)
    ((Stack.stage_open g r b U s).smul₀ ho.ne') ((Stack.stage_open g r b U t).smul₀ ho.ne')
    ((Stack.probe_open g r b U).smul₀ ho.ne') (hu s) (hu t) hz ?_
  rw [← smul_set_union,← smul_set_union]
  exact h.draw_safe hr hw
    (union_subset_union (union_subset (Stack.stage_sub ..) (Stack.stage_sub ..)) Subset.rfl)

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
