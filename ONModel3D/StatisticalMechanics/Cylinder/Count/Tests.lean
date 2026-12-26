module

public import ONModel3D.StatisticalMechanics.Cylinder.Count.Cutoff
import Mathlib.Tactic.Linarith

/-! A pair of continuous tests squeezes the open window, with exact values outside the two transition bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count

open Set

variable {a b δ : ℝ} {f g : ℝ → ℝ}

def pulse (a b x : ℝ) := if x ∈ Ioo a b then (1:ℝ) else 0

structure Tests (a b δ : ℝ) (f g : ℝ → ℝ) : Prop where
  left : Continuous f
  right : Continuous g
  lower : ∀ x, x * f x ≤ pulse a b x
  upper : ∀ x, pulse a b x ≤ x * g x
  agree : ∀ x, δ ≤ |x-a| → δ ≤ |x-b| → x * f x = x * g x

theorem tests (ha : 0 < a) (hδ : 0 < δ) (hd : δ < a) (b : ℝ) :
    ∃ f g, Tests a b δ f g := by
  obtain ⟨f, hf⟩ := cutoff (b := b) (u := a + δ) (v := b - δ) ha (by linarith) (by linarith)
  obtain ⟨g, hg⟩ := cutoff (a := a - δ) (b := b + δ) (u := a) (v := b)
    (sub_pos.mpr hd) (by linarith) (by linarith)
  refine ⟨f, g, hf.continuous, hg.continuous, ?_, ?_, ?_⟩
  · intro x
    unfold pulse
    split
    · exact (hf.range x).2
    next hx => exact (hf.zero x hx).le
  · intro x
    unfold pulse
    split
    next hx => exact (hg.one x ⟨hx.1.le, hx.2.le⟩).ge
    exact (hg.range x).1
  intro x hx hy
  by_cases hm : x ∈ Ioo a b
  · have h₁ : a + δ ≤ x := by
      rcases le_abs.mp hx with h|h <;> linarith only [hm.1,h,hδ]
    have h₂ : x ≤ b - δ := by
      rcases le_abs.mp hy with h|h <;> linarith only [hm.2,h,hδ]
    rw [hf.one x ⟨h₁,h₂⟩, hg.one x ⟨hm.1.le,hm.2.le⟩]
  have ho : x ∉ Ioo (a - δ) (b + δ) := by
    intro hn
    refine hm ⟨?_, ?_⟩
    · rcases le_abs.mp hx with h|h <;> linarith only [hn.1,h,hδ]
    rcases le_abs.mp hy with h|h <;> linarith only [hn.2,h,hδ]
  rw [hf.zero x hm, hg.zero x ho]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Count
end
