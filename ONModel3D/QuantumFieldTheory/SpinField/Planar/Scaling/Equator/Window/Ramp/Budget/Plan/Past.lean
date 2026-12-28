module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Exposure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Past.Total
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The magnetic windows stopped before the current level cost a uniform
negative power, both at the current boundary and between each other. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Filter Finset MeasureTheory Scale StatisticalMechanics

theorem past_bound {α C : ℝ} {J : ℕ} (ha : 0 < α) (ha' : α ≤ 1/8) (hc : 1 ≤ C)
    (hh : 0 < step J) (hf : step J ≤ tolerance α) :
    ∀ᶠ N : ℝ in atTop, ∀ {ν : State} {R : ℕ} {U : Finset Site}
      (t : Grid ν R N), t.α = α → t.C = C → t.J = J →
      ∀ (ω : t.Ω U) (i : ℕ), i < t.f →
      ∀ z ∈ t.good ω i, ∀ b ∈ t.selected ω ∩ t.alive i z,
        t.boundaryFee ω z i b + t.pairFee ω z i b ≤ N^(-(separation α / 8)) := by
  have _ := And.intro ha' (And.intro hc hh)
  have hs : 0 < separation α := by
    have h := margin_pos ha
    unfold separation
    linarith
  filter_upwards [(tendsto_rpow_atTop (by positivity : 0 < 3 * separation α / 8)).eventually_ge_atTop
    (Past.price C J), eventually_gt_atTop 0] with N hp hn ν R U t h₁ h₂ h₃ ω i hi z hz b hb
  have h := Past.total t hz hb hi (by rw [h₁, h₃]; exact hf)
  rw [h₁, h₂, h₃] at h
  refine h.trans ((mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hn.le _)).trans (le_of_eq ?_))
  rw [← Real.rpow_add hn]
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
