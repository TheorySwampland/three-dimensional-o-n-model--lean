module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Boundary

/-! Interpret the three pointwise region implications in the standard
cap geometry. The common map preserves disjointness of the receiver. -/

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

variable {d : ℝ}

namespace Packet

variable (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hd : Transit θ a b U s t d g Q)
include h hd

theorem rung (hw : w ∈ widths) (hr : r ∈ Local w)
    (hm : Seamless 𝓜) (hg : Corner.Rotations G ξ) (hl : Disk.Rotation.Line G ξ) :
    Stack.Rung 𝓜 a w (draw θ Q w r (stage g r b U s))
      (draw θ Q w r (stage g r b U t)) (draw θ Q w r (probe g r b U)) := by
  refine ⟨h.draw_stage_open hr.1 hw _,h.draw_stage_open hr.1 hw _,
    h.draw_probe_open hr.1 hw,h.draw_stage_seam hr.1 hw _ hm hg hl,
    ?_,?_,?_,h.draw_disjoint hr.1 ?_⟩
  · intro y hy
    obtain ⟨z,hz,he⟩ := draw_mem.mp hy
    have h₁ := (hd.localize w hw r hr z).1 hz
    rw [he] at h₁
    exact h₁
  · intro y hy
    obtain ⟨z,hz,he⟩ := draw_mem.mp hy.1
    have h₂ := (hd.localize w hw r hr z).2.1 ⟨hz,mt (h.draw_iff hr.1 he).mpr hy.2⟩
    rw [he] at h₂
    exact h₂
  · intro y hy
    obtain ⟨z,hz,he⟩ := draw_mem.mp hy
    have h₃ := (hd.localize w hw r hr z).2.2.1 hz
    rw [he] at h₃
    exact h₃
  exact Set.disjoint_left.mpr fun z hz hu =>
    hu.2 (subset_closure (Stack.stage_sub g r b U s hz))

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
