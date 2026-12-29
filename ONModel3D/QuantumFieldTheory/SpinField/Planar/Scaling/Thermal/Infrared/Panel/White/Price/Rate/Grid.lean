module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Price.Rate.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Definition
import Mathlib.Tactic.Linarith

/-! The active grid has room for the spatial row and all rounding losses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Equator.Window.Ramp.Budget.Plan.Scale
variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {i : ℕ}

theorem price_margin (hi : i < t.f) :
    let x := t.height i
    let z := t.height (i+1)
    let q := Q ν t.r N x
    let e := t.δ - 3 - q + 4*t.σ
    let v := t.δ - Equator.Window.Ramp.Budget.Plan.Scale.k t.α (Q ν t.r N) (D ν t.r N) x
    3*z+e ≤ -(margin t.α/2) ∧ v+3*z+e ≤ -(margin t.α/2) := by
  have h := t.stop.margin_bound (t.height_nonneg i) (t.height_mono hi.le)
  have hw := t.resolution.fine
  have hn := t.resolution.narrow
  have hp := t.resolution.reserve
  have he := sq_nonneg t.α
  simp only [t.height_succ, δ, σ]
  unfold margin at h ⊢
  unfold epsilon at h hw
  exact ⟨by linarith only [h.1, hw, hn, hp, he],
    by linarith only [h.2.1, hw, hn, hp, he]⟩

theorem stopped_weight (hi : i ≤ t.f) :
    N^(Q ν t.r N (t.height i) - Equator.Window.Ramp.Budget.Plan.Scale.k t.α (Q ν t.r N) (D ν t.r N) (t.height i)) ≤ 1 := by
  by_cases hzero : i = 0
  · subst i
    rw [t.height_zero, t.stop.start, t.stop.k_zero, sub_self, Real.rpow_zero]
  have hs := t.height_mono (Nat.pos_of_ne_zero hzero)
  rw [t.height_succ, t.height_zero, zero_add] at hs
  have h := t.stop.k_lower (t.height_nonneg i) ((t.height_mono hi).trans t.stop.unit)
  have hα := t.resolution.growth.pos
  have hstep := t.resolution.width
  have hprod := mul_nonneg hα.le hstep.le
  have he := mul_le_mul_of_nonneg_left hs hα.le
  unfold slack at h
  rw [← Real.rpow_zero N]
  apply Real.rpow_le_rpow_of_exponent_le t.size.one
  linarith only [h, hprod, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
