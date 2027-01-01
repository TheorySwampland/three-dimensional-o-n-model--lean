module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Definition
import Mathlib.Tactic.Linarith

/-! The moving chart has a continuous inverse at every fixed point of
the wide cap. The same inverse covers a spherical neighborhood of each tip. -/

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

namespace Packet

variable (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
include h

theorem chord_limit : a ∈ Ioc 0 (1/10^20:ℝ) :=
  ⟨h.chord.1,h.chord.2.trans (by norm_num)⟩

theorem guide (hr : r ∈ widths) (hw : w ∈ widths) :
    Stack.Rigid.Safe ((Q r).trans (Stack.Guide.turn w))
        (orbit (θ,r) • ball (g.center r) (g.radius r + 1/1000)) ∧
      ∀ x : Space, ‖x‖ = 1 → ‖x-north‖ ≤ 6/5 →
        -(99/100:ℝ) ≤ (Q r).symm x 0 ∧ ∃ z : ℂ, physical θ Q r z = x := by
  have hj : |lead s a b| ≤ 1/10^10 := by
    unfold lead
    split
    · norm_num
    rw [abs_of_pos h.active]
    linarith only [h.thin,h.chord.2]
  have hs := Stack.sites h.move h.wide hr
  exact Stack.Guide.transport h.tilt hr hw h.chord_limit h.wide h.move (h.near_width r hr)
    (Stack.P_edge hs.pos hs.start _ _) hj (h.view.point r hr)

theorem path (hw : w ∈ widths) (hy : y ∈ Pencil.wide a w) :
    ∃ f : ℝ → ℂ, ContinuousOn f widths ∧ ∀ r ∈ widths,
      physical θ Q r (f r) = Stack.Guide.turn w (stereo y) := by
  have hx : ‖Stack.Guide.turn w (stereo y)‖ = 1 := by rw [(Stack.Guide.turn w).norm_map,stereo_unit]
  have hb := Stack.Guide.wide (show Pencil.Small a from
    ⟨h.chord.1,h.chord.2.trans (by norm_num)⟩) hw hy
  exact Stack.Guide.track h.tilt h.view (fun r hr =>
    (by norm_num : (-1:ℝ) < -(99/100)).trans_le ((h.guide hr hw).2 _ hx hb).1) hx

theorem tip_preimage {j : ℝ} (hr : r ∈ widths) (hw : w ∈ widths)
    (hj : |j| = a) (hy : ‖stereo y-Stack.Guide.turn w (triple √(1-a^2) j 0)‖ < a/10^30) :
    ∃ z : ℂ, physical θ Q r z = Stack.Guide.turn w (stereo y) ∧
      ‖physical θ Q r z-triple √(1-a^2) j 0‖ < a/10^30 := by
  let x := Stack.Guide.turn w (stereo y)
  let p := triple √(1-a^2) j 0
  have hx : ‖x‖ = 1 := by unfold x; rw [(Stack.Guide.turn w).norm_map,stereo_unit]
  have hp : ‖x-p‖ < a/10^30 := by
    rw [← (Stack.Guide.turn w).norm_map,map_sub,show Stack.Guide.turn w x = stereo y from Stack.Guide.twice ..]
    exact hy
  have he : ‖p-north‖ = ‖place a-north‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,dot,dot,Matrix.vec3_dotProduct,Matrix.vec3_dotProduct]
    simp only [p,place,north,PiLp.sub_apply,triple_zero,triple_one,triple_two]
    linarith only [sq_abs j,congrArg (fun r : ℝ => r^2) hj]
  have ht := dist_triangle x p north
  simp only [dist_eq_norm] at ht
  have hh : ‖x-north‖ ≤ 6/5 :=
    by linarith only [ht,hp,he,Stack.Guide.close h.chord_limit,h.chord.2]
  obtain ⟨z,hz⟩ := ((h.guide hr hw).2 _ hx hh).2
  exact ⟨z,hz,by rw [hz]; exact hp⟩

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
