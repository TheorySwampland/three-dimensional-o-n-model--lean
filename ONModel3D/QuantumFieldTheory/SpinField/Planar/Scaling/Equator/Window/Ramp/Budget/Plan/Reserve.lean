module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Resolution
import Mathlib.Tactic.Linarith

/-! Choose the clearance exponent after the grid and the information
saving. The width and occupation exponents are separate fixed fractions
of this clearance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan

open Scale

structure Reserve (α : ℝ) (J : ℕ) where
  β : ℝ
  pos : 0 < β
  tiny : 4*β ≤ gap α
  small : 12*β ≤ 1
  relative : β ≤ epsilon α
  wall : 4*β ≤ sigma α (step J)

variable {α κ : ℝ} {J : ℕ}

theorem reserve (ha : 0 < α) (hh : 0 < step J) (hk : 0 < κ) :
    ∃ u : Reserve α J, 26*u.β ≤ κ := by
  let b := min (min (gap α / 4) (1/12))
    (min (epsilon α) (min (sigma α (step J)/4) (κ/26)))
  have hb : 0 < b := by
    have := sigma_pos ha hh
    have := gap_pos ha
    have := epsilon_pos ha
    unfold b
    positivity
  have h₁ : b ≤ min (gap α / 4) (1/12) := min_le_left _ _
  have h₂ : b ≤ min (epsilon α) (min (sigma α (step J)/4) (κ/26)) := min_le_right _ _
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₂
  obtain ⟨h₇,h₈⟩ := le_min_iff.mp h₆
  exact ⟨⟨b,hb,by linarith only [h₃],by linarith only [h₄],h₅,by linarith only [h₇]⟩,
    show 26*b ≤ κ by linarith only [h₈]⟩

namespace Reserve

variable (a : Reserve α J)

def η := a.β / 100
def γ := a.β / 10000

theorem time : 0 < a.η := div_pos a.pos (by norm_num)
theorem width : 0 < a.γ := div_pos a.pos (by norm_num)
theorem distance : 100*a.η ≤ a.β := by unfold η; linarith
theorem transit : 100*a.γ ≤ a.η := by unfold γ η; linarith
theorem boundary : 100*a.η ≤ sigma α (step J) / 2 / 2 := by
  unfold η
  linarith only [a.wall]

theorem cost : 0 < epsilon α - 2*a.η := by
  unfold η
  linarith only [a.relative,a.pos]

theorem order : a.γ ≤ a.β := by
  linarith only [a.width,a.transit,a.distance]

end Reserve

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan
end
