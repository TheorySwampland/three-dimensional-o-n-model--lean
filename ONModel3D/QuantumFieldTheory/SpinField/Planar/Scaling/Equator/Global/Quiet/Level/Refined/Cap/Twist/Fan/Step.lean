module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fan.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! During a full revolution the prefixes are nested and each change
is concentrated in a ball of radius four angular widths. The first and
last steps include the circular offset at the joining point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan

open Real Set Metric

variable {u p q a w : ℝ} {z : ℂ}

structure Strip (p q u : ℝ) : Prop where
  positive : 0 < u
  narrow : u ≤ 1/8
  inside : 1-u ≤ p
  order : p ≤ q
  outside : q ≤ 1

structure Step (p q u a w : ℝ) : Prop extends Strip p q u where
  thin : 16*u ≤ w
  start : a = 0 ∨ w ≤ a
  finish : a+w = 2*π ∨ a+w+w ≤ 2*π

namespace Step

variable (h : Step p q u a w)

include h

theorem pos : 0 < w := by linarith only [h.thin,h.positive]

theorem nonneg : 0 ≤ a := by
  rcases h.start with rfl|ht
  · exact le_rfl
  exact h.pos.le.trans ht

theorem last : a+w ≤ 2*π := by
  rcases h.finish with ht|ht <;> linarith only [ht,h.pos]

theorem coordinates (hz : ‖z‖ ∈ Ico p q) :
    ∃ δ ∈ Icc 0 (4*u), ∃ θ ∈ Ioc (-δ) (2*π-δ), z = ‖z‖ • point θ ∧
      (z ∈ region p q a ↔ 0 < a ∧ θ < a+δ) ∧
      (z ∈ region p q (a+w) ↔ θ < a+w+δ ∨ a+w = 2*π) := by
  have hr : ‖z‖ ∈ Icc (1-u) 1 := ⟨h.inside.trans hz.1,hz.2.le.trans h.outside⟩
  have h₀ : 0 < ‖z‖ := by linarith only [hr.1,h.narrow]
  obtain ⟨δ,hδ,he⟩ := offset h.positive h.narrow hr
  have hv : δ ∈ Icc (0:ℝ) 1 := ⟨hδ.1,by linarith only [hδ.2,h.narrow]⟩
  obtain ⟨θ,hθ,ht⟩ := polar z hv.1 hv.2
  have hi (t : ℝ) : z ∈ region p q t ↔ ‖z‖ • point θ ∈ sweep t := by
    rw [region,mem_union,mem_inter_iff,mem_ball_zero_iff,mem_ball_zero_iff,
      or_iff_right hz.1.not_gt,and_iff_right hz.2,← ht]
  have hw : 2*δ < w := by linarith only [hδ.2,h.thin,h.positive]
  refine ⟨δ,hδ,θ,hθ,ht,?_,?_⟩
  · rw [hi]
    rcases h.start with rfl|ha
    · simp [sweep]
    rw [sweep_iff h₀ he hv hθ (hw.trans_le ha) (by linarith only [h.last,hw]),
      and_iff_right (h.pos.trans_le ha)]
  rw [hi]
  refine sweep_mem h₀ he hv hθ (by linarith only [hw,h.nonneg]) ?_
  exact (or_comm.mp h.finish).imp_left fun ha => by linarith only [ha,hw]

theorem nested : region p q a ⊆ region p q (a+w) := by
  intro z hz
  by_cases hi : z ∈ ball (0:ℂ) p
  · exact inner p q _ hi
  have hr : ‖z‖ ∈ Ico p q := ⟨le_of_not_gt fun hh => hi (mem_ball_zero_iff.mpr hh),
    mem_ball_zero_iff.mp (outer h.order a hz)⟩
  obtain ⟨_,_,_,_,_,h₁,h₂⟩ := h.coordinates hr
  exact h₂.mpr (.inl (by linarith only [(h₁.mp hz).2,h.pos]))

theorem segment (hz : z ∈ region p q (a+w) \ region p q a) : dist z (point a) ≤ 4*w := by
  have hr : ‖z‖ ∈ Ico p q :=
    ⟨le_of_not_gt fun hh => hz.2 (inner p q a (mem_ball_zero_iff.mpr hh)),
      mem_ball_zero_iff.mp (outer h.order _ hz.1)⟩
  obtain ⟨δ,hδ,θ,hθ,ht,h₁,h₂⟩ := h.coordinates hr
  have hl : a-δ ≤ θ := by
    rcases h.nonneg.eq_or_lt with he|he
    · linarith only [he,hθ.1]
    have hn := mt h₁.mpr hz.2
    linarith only [le_of_not_gt fun hh => hn ⟨he,hh⟩,hδ.1]
  have hu : θ ≤ a+w+δ := by
    rcases h₂.mp hz.1 with hh|hh <;> linarith only [hh,hθ.2,hδ.1]
  have hv : |θ-a| ≤ w+4*u := abs_le.mpr
    ⟨by linarith only [hl,hδ.2,h.pos],by linarith only [hu,hδ.2]⟩
  rw [ht]
  exact (from_circle (hr.2.le.trans h.outside) (h.inside.trans hr.1) θ a).trans
    (by linarith only [hv,h.thin,h.positive])

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fan
end
