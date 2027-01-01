module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Guide.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Open

/-! Apply the physical dilation, the marker alignment, and the final
choice of standard cap chart to all regions by the same map. -/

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

def draw (θ : ℝ) (Q : ℝ → Rigid) (w r : ℝ) (A : Set ℂ) :=
  Stack.Rigid.act ((Q r).trans (Stack.Guide.turn w)) (orbit (θ,r) • A)

theorem draw_mem : y ∈ draw θ Q w r A ↔
    ∃ z ∈ A, physical θ Q r z = Stack.Guide.turn w (stereo y) := by
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,he⟩
    refine ⟨z,hz,?_⟩
    change stereo y = Stack.Guide.turn w (physical θ Q r z) at he
    rw [he]
    exact (Stack.Guide.twice ..).symm
  rintro ⟨z,hz,he⟩
  refine ⟨_,⟨z,hz,rfl⟩,?_⟩
  change stereo y = Stack.Guide.turn w (physical θ Q r z)
  rw [he]
  exact (Stack.Guide.twice ..).symm

namespace Packet

variable (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
include h

theorem draw_iff (hr : r ∈ widths) (hz : physical θ Q r z = Stack.Guide.turn w (stereo y)) :
    y ∈ draw θ Q w r A ↔ z ∈ A := by
  refine draw_mem.trans ⟨?_,fun h => ⟨z,h,hz⟩⟩
  rintro ⟨p,hp,he⟩
  have hh : p = z := Stack.Guide.unique (orbit_pos (z := (θ,r)) ⟨h.tilt,hr⟩)
    (A := Q r) (he.trans hz.symm)
  rwa [← hh]

theorem draw_disjoint (hr : r ∈ widths) (hd : Disjoint A B) :
    Disjoint (draw θ Q w r A) (draw θ Q w r B) := by
  refine Set.disjoint_left.mpr fun _ h₁ h₂ => ?_
  obtain ⟨_,ha,he⟩ := draw_mem.mp h₁
  exact Set.disjoint_left.mp hd ha ((h.draw_iff hr he).mp h₂)

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
