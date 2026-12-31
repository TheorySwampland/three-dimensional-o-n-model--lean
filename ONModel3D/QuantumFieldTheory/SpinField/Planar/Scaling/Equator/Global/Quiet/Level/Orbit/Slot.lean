module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Fan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Arc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A thin observation in the overlap of the two pivot charts.
The same angular increment covers the original observation and its
image, even when the observation has been reflected across the line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Real Set Metric
open Pivot (spin spin_norm swing spin_delta_re Band)

structure Slot (l s : ℝ) (Y : Set ℂ) : Prop where
  size : Scale l s
  range : ∀ z ∈ Y, z.re ∈ Icc (l/200) (l/50)
  height : ∀ z ∈ Y, |z.im| ≤ 64*thickness s

variable {z : ℂ} {l s t : ℝ} {Y : Set ℂ}

theorem Scale.narrow (h : Scale l s) : 1000000*thickness s ≤ l := by
  have ht := h.thin
  unfold fraction at ht
  linarith only [ht,h.length.1]

theorem Scale.radius_size (h : Scale l s) : Orbit.radius l ∈ Ioc (0:ℝ) (1/1000) := by
  have hh := h.length.2
  unfold limit at hh
  unfold Orbit.radius
  exact ⟨half_pos h.length.1,by linarith only [hh]⟩

theorem Scale.fits (h : Scale l s) : 10000 * chip l ≤ radius l := by
  unfold chip ratio radius
  linarith only [h.length.1]

namespace Slot

variable (h : Slot l s Y)
include h

theorem small (hz : z ∈ Y) : ‖z‖ < l/10 := by
  obtain ⟨hx,hy⟩ := h.range z hz
  have hi := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos (by linarith only [hx,h.size.length.1] : 0 < z.re)] at hi
  linarith only [hi,hy,h.height z hz,h.size.narrow,h.size.length.1]

theorem forward (hz : z ∈ Y) : ‖z‖/2 < z.re := by
  obtain ⟨hx,_⟩ := h.range z hz
  have hi := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos (by linarith only [hx,h.size.length.1] : 0 < z.re)] at hi
  linarith only [hi,hx,h.height z hz,h.size.narrow,h.size.length.1]

theorem lower (hz : z ∈ Y) : l/200 ≤ ‖z‖ :=
  (h.range z hz).1.trans (Complex.re_le_norm z)

theorem near : Disjoint Y (ball 0 (2*chip l)) := by
  refine disjoint_left.mpr fun z hz hm => ?_
  have hh := mem_ball_zero_iff.mp hm
  unfold chip ratio at hh
  linarith only [hh,h.lower hz,h.size.length.1]

theorem far : Disjoint (J '' Y) (ball 0 (2*chip l)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨z,hz,rfl⟩ hm
  have ht := mem_ball_zero_iff.mp hm
  rw [J_norm] at ht
  have hn : 0 < ‖z‖ := by linarith only [h.lower hz,h.size.length.1]
  have hi : ‖z‖ ≤ 1 := by linarith only [h.small hz,length_small h.size.length]
  linarith only [(div_lt_iff₀ hn).mp ht,
    mul_le_mul h.size.chip_small hi hn.le (by norm_num)]

theorem visible (ht : t ∈ Icc 0 turn) : swing Y t ⊆ fan (l/100) := by
  intro z hz
  have hh := h.forward hz
  rw [spin_norm] at hh
  have he := spin_delta_re (-t) z
  rw [abs_neg,abs_of_nonneg ht.1] at he
  exact fan_right (by have := h.size.length.1; positivity)
    (by linarith only [hh,(abs_le.mp he).2,
      mul_le_mul_of_nonneg_right (time_short ht).2 (norm_nonneg z),norm_nonneg z])

theorem band (hr : l/10 ≤ t) : Band bottom Y t (angle l s) := by
  have hp := h.size.length.1
  have hf := thickness_pos s
  have hh (z : ℂ) (hz : z ∈ Y) : 100*thickness s ≤ angle l s*‖z‖/16 := by
    unfold angle
    field_simp
    linarith only [h.lower hz,hp]
  have hx (z : ℂ) (hz : z ∈ Y) (y : ℝ) (hy : |y| ≤ thickness s) :
      ‖(⟨z.re,y⟩:ℂ)‖ < t ∧ ‖(⟨z.re,y⟩:ℂ)-z‖ ≤ angle l s*‖z‖/16 := by
    obtain ⟨hl,hu⟩ := h.range z hz
    constructor
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      change |z.re|+|y| < t
      rw [abs_of_pos (by linarith only [hl,hp] : 0 < z.re)]
      linarith only [hu,hy,h.size.narrow,hp,hr]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re,Complex.sub_im]
    change |z.re-z.re|+|y-z.im| ≤ _
    rw [sub_self,abs_zero,zero_add]
    exact (abs_sub _ _).trans (by linarith only [hy,h.height z hz,hh z hz,hf])
  exact ⟨fun _ hz => (h.small hz).trans_le hr,fun _ => h.forward,
    fun z hz => ⟨⟨z.re,-thickness s⟩,neg_lt_zero.mpr hf,hx z hz _ (by rw [abs_neg,abs_of_pos hf])⟩,
    fun z hz => ⟨⟨z.re,0⟩,lt_irrefl (0:ℝ),hx z hz _ (by rw [abs_zero]; exact hf.le)⟩⟩

end Slot
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
