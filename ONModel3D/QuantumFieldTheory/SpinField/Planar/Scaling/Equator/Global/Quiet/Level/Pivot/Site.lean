module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Edge.Shoulder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Away from the circular end the strip sees the original arc
on its left and the turned arc on its right. At the pivot the two
shoulders are already part of the turned arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Metric Real Set
open Strong.Edge (coord band Shoulder Sides)
open Strong.Taper (real_re real_im band_frame)

variable {D W U N : Set ℂ} {r l s g t a b e : ℝ} {z c : ℂ} {u : Circle}

theorem shoulder_change (h : Nonempty (Shoulder D c u a e))
    (he : ∀ z ∈ band c u a e, z ∈ N ↔ z ∈ D) : Nonempty (Shoulder N c u a e) := by
  obtain ⟨h⟩ := h
  have hh : N ∩ band c u a e = D ∩ band c u a e := by
    ext z
    exact and_congr_left (he z)
  exact ⟨h.center,h.radius,h.large,by rw [hh]; exact h.round,h.across,h.slope⟩

theorem Thin.edge (h : Thin D r) (hz : z ∈ frontier D) (hr : ‖z‖ < 2*r) :
    10^15*|z.im| ≤ ‖z‖ := by
  have ho : IsOpen {z : ℂ | ‖z‖ < 2*r} := isOpen_lt continuous_norm continuous_const
  have hl : z ∈ closure (D ∩ {z : ℂ | ‖z‖ < 2*r}) := by
    rw [inter_comm]
    exact ho.inter_closure ⟨hr,hz.1⟩
  have hu : z ∈ closure (Dᶜ ∩ {z : ℂ | ‖z‖ < 2*r}) := by
    rw [inter_comm]
    apply ho.inter_closure
    exact ⟨hr,(show z ∈ frontier Dᶜ by rwa [frontier_compl]).1⟩
  have hh : 10^15*z.im ≤ ‖z‖ := closure_minimal (show D ∩ {z : ℂ | ‖z‖ < 2*r} ⊆ {z : ℂ | 10^15*z.im ≤ ‖z‖} from fun z hz => h.high z hz.1 hz.2)
    (isClosed_le (continuous_const.mul Complex.continuous_im) continuous_norm) hl
  have ht : -‖z‖ ≤ 10^15*z.im := closure_minimal (show Dᶜ ∩ {z : ℂ | ‖z‖ < 2*r} ⊆ {z : ℂ | -‖z‖ ≤ 10^15*z.im} from fun z hz => h.low z hz.1 hz.2)
    (isClosed_le continuous_norm.neg (continuous_const.mul Complex.continuous_im)) hu
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 10^15),← abs_mul]
  exact abs_le.mpr ⟨ht,hh⟩

namespace Strip

variable (p : Strip D W r l s g)
include p

omit p in
theorem membership (hw : z ∈ W) (hr : z ∈ ball 0 r) :
    z ∈ strip D W r l t ↔ z ∈ swing D l ∧ (z ∈ D ∨ t < z.re) := by
  exact ⟨fun h => ⟨h.1.2.1,h.2⟩,fun h => ⟨⟨⟨⟨h.1,hr⟩,hw⟩,h.1,hr⟩,h.2⟩⟩

theorem original (hw : z ∈ W) (hr : z ∈ ball 0 r) (hz : z.re ∈ Icc 0 t) :
    z ∈ strip D W r l t ↔ z ∈ D := by
  rw [membership hw hr]
  refine ⟨fun h => h.2.resolve_right hz.2.not_gt,fun h => ⟨?_,.inl h⟩⟩
  rw [← swing_zero D] at h
  exact p.graph.right (mem_ball_zero_iff.mp hr) ⟨le_rfl,by norm_num⟩ p.time p.time.1 hz.1 h

theorem turned (hw : z ∈ W) (hr : z ∈ ball 0 r) (hz : z.re ≤ 0 ∨ t < z.re) :
    z ∈ strip D W r l t ↔ z ∈ swing D l := by
  rw [membership hw hr]
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  rcases hz with hx|hx
  · left
    rw [← swing_zero D]
    exact p.graph.left (mem_ball_zero_iff.mp hr) ⟨le_rfl,by norm_num⟩ p.time p.time.1 hx h
  exact .inr hx

theorem flat (hc : c.im = 0) (ha : 0 < a) (hm : ‖c‖ ≤ 10^12*a)
    (hi : ball c (24*a) ⊆ W ∩ ball 0 r) (hz : z ∈ frontier (strip D W r l t))
    (hd : dist z c < 18*a) : |(coord c 1 z).im| ≤ a := by
  have hr : z ∈ ball c (24*a) := mem_ball.mpr (by linarith only [hd,ha])
  have hb := hi hr
  have hl : ‖z‖ < 2*r := (mem_ball_zero_iff.mp hb.2).trans_le
    (by linarith only [p.size.1])
  have hu : 10^15*|z.im| ≤ ‖z‖ := by
    have hh : z ∈ closure (swing D l) := closure_mono
      (show strip D W r l t ⊆ swing D l from fun _ h => h.1.2.1) hz.1
    have hn : z ∉ strip D W r l t :=
      fun hm => hz.2 (by rw [(p.strip_open _).interior_eq]; exact hm)
    by_cases hc : z ∈ swing D l
    · have he : z ∉ D := fun he => hn ((membership hb.1 hb.2).mpr ⟨hc,.inl he⟩)
      have hh' := p.roof.high z hc hl
      have ht := p.floor.low z he hl
      rw [← abs_of_pos (by norm_num : (0:ℝ) < 10^15),← abs_mul]
      exact abs_le.mpr ⟨ht,hh'⟩
    exact p.roof.edge ⟨hh,fun hi => hc (interior_subset hi)⟩ hl
  have hs := dist_triangle z c 0
  rw [dist_zero_right,dist_zero_right] at hs
  rw [real_im hc]
  linarith only [hs,hu,hm,hd,ha]

theorem interior_ball (ht : t ∈ Ioc 0 (r-r/10000)) (ha : a ≤ t/10^6) :
    ball (t:ℂ) (24*a) ⊆ W ∩ ball 0 r := by
  have hh : 24*a ≤ t/100 := by linarith only [ht.1,ha]
  refine subset_inter ((ball_subset_ball hh).trans (p.room _ ⟨ht.1,by linarith only [ht.2,ht.1]⟩)) ?_
  intro z hz
  have he := dist_triangle z (t:ℂ) 0
  rw [dist_zero_right (t:ℂ),Complex.norm_real,Real.norm_of_nonneg ht.1.le] at he
  exact mem_ball.mpr (by linarith only [he,mem_ball.mp hz,ht.2,ha,ht.1])

theorem interior_sides (ht : t ∈ Ioc 0 (r-r/10000))
    (ha : a ∈ Icc (t/10^12) (t/10^6))
    (h₁ : Nonempty (Shoulder D (t:ℂ) 1 a (-1)))
    (h₂ : Nonempty (Shoulder (swing D l) (t:ℂ) 1 a 1)) :
    Sides (strip D W r l t) (t:ℂ) 1 a := by
  have hp : 0 < a := by linarith only [ha.1,ht.1]
  have hh := p.interior_ball ht ha.2
  refine ⟨hp,p.strip_open _,fun _ => p.flat (Complex.ofReal_im _) hp ?_ hh,?_⟩
  · rw [Complex.norm_real,Real.norm_of_nonneg ht.1.le]
    linarith only [ha.1]
  intro e he
  have hi (z : ℂ) (hz : z ∈ band (t:ℂ) 1 a e) :=
    hh (mem_ball.mpr (band_frame he hp hz))
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
  · refine shoulder_change h₂ fun z hz => p.turned (hi z hz).1 (hi z hz).2 (.inr ?_)
    have hx := hz.1.1
    rw [real_re,Complex.ofReal_re] at hx
    linarith only [hx,hp]
  refine shoulder_change h₁ fun z hz => p.original (hi z hz).1 (hi z hz).2 ?_
  have hx := hz.1
  rw [real_re,Complex.ofReal_re] at hx
  exact ⟨by linarith only [hx.2,ha.2,ht.1],by linarith only [hx.1,hp]⟩

theorem last_sides (ht : t ∈ Ioc 0 (g/100))
    (h : ∀ e : ℝ, |e| = 1 → Nonempty (Shoulder (swing D l) 0 1 t e)) :
    Sides (strip D W r l t) 0 1 t := by
  have hi : ball (0:ℂ) (24*t) ⊆ W ∩ ball 0 r :=
    subset_inter ((ball_subset_ball (by linarith only [ht.2,p.positive])).trans p.pivot)
      (ball_subset_ball (by linarith only [ht.2,p.inside,p.small,ht.1]))
  refine ⟨ht.1,p.strip_open _,fun _ => p.flat Complex.zero_im ht.1 ?_ hi,?_⟩
  · rw [norm_zero]
    linarith only [ht.1]
  intro e he
  refine shoulder_change (h e he) fun z hz => ?_
  have hh := hi (mem_ball.mpr (band_frame he ht.1 hz))
  refine p.turned hh.1 hh.2 ?_
  have hx := hz.1.1
  rw [real_re,Complex.zero_re] at hx
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl
  · exact .inr (by linarith only [hx,ht.1])
  exact .inl (by linarith only [hx,ht.1])

end Strip
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
