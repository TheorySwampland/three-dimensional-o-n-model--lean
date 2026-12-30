module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A band whose thickness is small relative to its distance
from the pivot is bracketed by two turns of the given graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set

structure Band (D Y : Set ℂ) (R d : ℝ) : Prop where
  radius : ∀ z ∈ Y, ‖z‖ < R
  right : ∀ z ∈ Y, ‖z‖/2 < z.re
  inner : ∀ z ∈ Y, ∃ u ∈ D, ‖u‖ < R ∧ ‖u-z‖ ≤ d*‖z‖/16
  outer : ∀ z ∈ Y, ∃ u ∉ D, ‖u‖ < R ∧ ‖u-z‖ ≤ d*‖z‖/16

variable {D Y : Set ℂ} {R d t : ℝ} {z : ℂ}

theorem spin_height (hd : d ∈ Ioc (0:ℝ) (1/100)) (hz : ‖z‖/2 < z.re) :
    (spin (-d) z).im < z.im - 2*d*‖z‖/5 ∧ z.im + 2*d*‖z‖/5 < (spin d z).im := by
  obtain ⟨u,hu,he⟩ := spin_mean (neg_lt_zero.mpr hd.1) z
  obtain ⟨w,hw,hf⟩ := spin_mean hd.1 z
  have h (v : ℝ) (hv : |v| ≤ 1/100) : 2*d*‖z‖/5 < d*(spin v z).re := by
    have h₀ : 2*‖z‖/5 < (spin v z).re := by
      linarith only [hz,(abs_le.mp (spin_delta_re v z)).1,
        mul_le_mul_of_nonneg_right hv (norm_nonneg z),norm_nonneg z]
    linarith only [mul_lt_mul_of_pos_left h₀ hd.1]
  rw [spin_zero] at he hf
  have ha := h u (abs_le.mpr ⟨by linarith only [hu.1,hd.2],by linarith only [hu.2]⟩)
  have hb := h w (abs_le.mpr ⟨by linarith only [hw.1],by linarith only [hw.2,hd.2]⟩)
  constructor <;> linarith only [ha,hb,he,hf]

theorem near_im (x y : ℂ) : x.im - y.im ≤ ‖x-y‖ := by
  rw [← Complex.sub_im]
  exact (le_abs_self _).trans (Complex.abs_im_le_norm _)

namespace Band

variable (b : Band D Y R d) (g : Shallow D R) (hd : d ∈ Ioc (0:ℝ) (1/100))

include b g hd

theorem inside (hz : z ∈ Y) : spin (-d) z ∈ D := by
  by_contra h
  obtain ⟨u,hu,hr,he⟩ := b.inner _ hz
  have hc := g.slope u hr hu _ ((spin_norm (-d) z).trans_lt (b.radius _ hz)) h
  have ht := norm_sub_le_norm_sub_add_norm_sub u z (spin (-d) z)
  have hm := near_im z u
  rw [norm_sub_rev z] at hm
  rw [norm_sub_rev z] at ht
  have h₁ := spin_near (-d) z
  rw [abs_neg,abs_of_nonneg hd.1.le] at h₁
  linarith only [hc,ht,he,hm,h₁,(spin_height hd (b.right _ hz)).1,
    mul_nonneg hd.1.le (norm_nonneg z)]

theorem outside (hz : z ∈ Y) : spin d z ∉ D := by
  intro h
  obtain ⟨u,hu,hr,he⟩ := b.outer _ hz
  have hc := g.slope _ ((spin_norm d z).trans_lt (b.radius _ hz)) h u hr hu
  have ht := norm_sub_le_norm_sub_add_norm_sub (spin d z) z u
  rw [norm_sub_rev z u] at ht
  have h₁ := spin_near d z
  rw [abs_of_nonneg hd.1.le] at h₁
  linarith only [hc,ht,he,near_im u z,h₁,(spin_height hd (b.right _ hz)).2,
    mul_nonneg hd.1.le (norm_nonneg z)]

theorem after (t : ℝ) : swing Y t ⊆ swing D (t+d) := by
  intro z hz
  change spin (-(t+d)) z ∈ D
  rw [neg_add_rev,spin_add]
  exact b.inside g hd hz

theorem before (t : ℝ) : Disjoint (swing D (t-d)) (swing Y t) := by
  refine Set.disjoint_left.mpr fun z hz hy => b.outside g hd hy ?_
  rw [← spin_add,show d + -t = -(t-d) by ring]
  exact hz

end Band
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
