module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Middle.Region
import Mathlib.Tactic.Linarith

/-! Both lower cuts lie in the known region on their required sides.
On the moving wing, outside the central disk, the new circle agrees
with a portion already disclosed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle

open Set Real Biarc Tip Wing
open Refined.Latitude (belt widths sin_pos_belt)
open scoped RealInnerProductSpace
open scoped Classical

theorem guard_of_lower {f : Frame} {c s w b : ℝ} {z : ℂ}
    (hz : z ∈ (f).lower (c,s) w b) :
    (coord f (stereo z) ≤ 0 ∧ Guard f w b c (stereo z)) ∨
      (0 < coord f (stereo z) ∧ Guard f w b s (stereo z)) := by
  have hd := (f).panel_depth (p := (c,s)) (t := 0) (y := stereo z) hz.1.2
  have he := hz.2.imp_right (fun h => (f).panel_depth (p := (c,s)) (t := b) (y := stereo z) h)
  unfold Frame.depth at hd he
  unfold coord
  split at hd <;> rename_i hx
  · rw [ite_eq_left hx] at he
    exact .inl ⟨hx,hd,he⟩
  rw [ite_eq_right hx] at he
  exact .inr ⟨lt_of_not_ge hx,hd,he⟩

namespace Pass

variable {a : Axis} {θ r q w t u h d L k : ℝ} {z : ℂ} (p : Pass a θ r q w t u h d L k)
include p

local notation "f" => a.old θ r
local notation "g" => a.frame θ r k
local notation "Y" => stereo z
local notation "P" => view θ r q h d t
local notation "U" => view θ r q h d u
local notation "X" => new θ r q h d t u
local notation "s₀" => bend r
local notation "b₀" => Frame.width w (L*d)

theorem weak (hz : z ∈ (g).disk (2*w)) (he : 11*d < (g).score s₀ Y) :
    z ∈ P := by
  obtain ⟨h₁,h₂⟩ := right_bend p.loc.radius
  have ha : |s₀| ≤ 10 := abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩
  have hh := (abs_le.mp (a.score_error θ r k (stereo_unit z) ha)).2
  exact .inl ((p.old_cap (p.contained hz)).mpr (by linarith only [he,hh,p.speed]))

theorem prior (hz : z ∈ (g).disk (2*w)) (hc : 0 < coord g Y)
    (he : Guard g w b₀ s₀ Y) : z ∈ P := by
  rcases he.2 with hx|hx
  · rcases p.mode with h₀|h₀
    · have hh := he.1
      rw [h₀.2] at hh
      exact .inl ((p.old_cap (p.contained hz)).mpr hh)
    have hk : k ≤ 0 := by linarith only [h₀.2,p.step.time]
    have ha := (p.cap (p.contained hz) hk).mpr he.1
    rw [h₀.2] at ha
    by_cases hi : z ∈ tube (θ,r) 0 h
    · exact .inl hi
    have hb := band_of_added p.loc.angle p.loc.radius p.time p.short.1 ha hi
    obtain ⟨hl,hu⟩ := p.loc.filled p.step hb p.speed hz hx hc
    exact .inr ⟨⟨ha,(p.loc.local_window (p.contained hz)).1⟩,
      by linarith only [hl,h₀.1],hu⟩
  exact p.weak hz (by linarith only [hx,p.step.width,p.step.time])

theorem before {c : ℝ} (ha : c+1 ≤ s₀)
    (hz : z ∈ (g).lower (c,s₀) w b₀) : z ∈ P := by
  rcases guard_of_lower hz with ⟨_,hr⟩|⟨hc,hr⟩
  · exact p.weak hz.1.1 (hr.rise p.step (stereo_unit z) ha)
  exact p.prior hz.1.1 hc hr

theorem after {c : ℝ} (ha : |c| ≤ 10)
    (hz : z ∈ (g).lower (c,s₀) w b₀) (hg : z ∈ gate f 0) : z ∈ P := by
  rcases guard_of_lower hz with ⟨hc,hr⟩|⟨hc,hr⟩
  · have ht := (abs_le.mp ((a.tangent_error θ r k (stereo_unit z)).trans p.speed)).1
    have hv : |coord g Y| ≤ d := abs_le.mpr
      ⟨by linarith only [ht,show coord f Y < 0 from hg],hc.trans p.step.time.le⟩
    obtain ⟨h₁,h₂⟩ := right_bend p.loc.radius
    have hh : ‖Y-(g).base‖ < 2*w := hz.1.1
    exact p.weak hz.1.1 (hr.cross p.step (stereo_unit z)
      (by linarith only [hh,p.loc.tiny]) hv ha
      (abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩))
  exact p.prior hz.1.1 hc hr

end Pass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Middle
end
