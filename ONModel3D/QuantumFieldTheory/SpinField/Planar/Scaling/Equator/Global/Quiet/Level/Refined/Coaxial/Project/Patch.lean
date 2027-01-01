module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Rung
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Protect

/-! At each contact, the frame is pinned at the prescribed marker.
The complement of the condition within the base only uses the tiny tip disks. -/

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

variable {d : ℝ}

namespace Packet

variable (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hd : Transit θ a b U s t d g Q)
include h hd

theorem spherical (hw : w ∈ widths) (hr : r ∈ Local w) :
    Stack.Buffer.Spherical a w (T r) (V r) (M r) (N r)
      (draw θ Q w r (stage g r b U s)) (draw θ Q w r (probe g r b U)) (Stack.Guide.turn w) := by
  have h₁ : |-a| = a := by rw [abs_neg,abs_of_pos h.chord.1]
  have h₂ := abs_of_pos h.chord.1
  refine ⟨Stack.Guide.anchor hw h.chord_limit h₁,Stack.Guide.anchor hw h.chord_limit h₂,
    ?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,ht⟩ := h.tip_preimage hr.1 hw h₁ hy
    obtain ⟨hn,he⟩ := hd.left r hr.1 z ht
    refine ⟨mt (h.draw_iff hr.1 hz).mp hn,?_⟩
    rw [h.draw_iff hr.1 hz,Stack.Guide.turn_symm,← hz]
    exact he.trans (h.view.first r hr.1 z)
  · intro y hy
    obtain ⟨z,hz,ht⟩ := h.tip_preimage hr.1 hw h₂ hy
    obtain ⟨hn,he⟩ := hd.right r hr.1 z ht
    refine ⟨mt (h.draw_iff hr.1 hz).mp hn,?_⟩
    rw [h.draw_iff hr.1 hz,Stack.Guide.turn_symm,← hz]
    exact he.trans (h.view.second r hr.1 z)
  intro y hy
  have hu : y ∈ Pencil.wide a w := (top_wide a w) (Stack.inner a w hy.1)
  obtain ⟨f,_,hf⟩ := h.path hw hu
  have hz := hf r hr.1
  have hn : f r ∉ stage g r b U s :=
    fun h' => hy.2 (subset_closure ((h.draw_iff hr.1 hz).mpr h'))
  have ht := (hd.localize w hw r hr (f r)).2.2.2
  rw [hz] at ht
  have hp (j : ℝ) : ‖stereo y-Stack.Guide.turn w (triple √(1-a^2) j 0)‖ =
      ‖Stack.Guide.turn w (stereo y)-near a j‖ := by
    rw [← (Stack.Guide.turn w).norm_map (stereo y-_),map_sub,
      show Stack.Guide.turn w (Stack.Guide.turn w (triple √(1-a^2) j 0)) = near a j from Stack.Guide.twice ..]
  rw [hp,hp]
  exact ht hy.1 hn

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
