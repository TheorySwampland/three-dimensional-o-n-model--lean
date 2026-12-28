module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Background
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The outer endpoint is tested at finite distance. The terminal
magnetic history supplies the denominator for the near-leg bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A)
open Return (Active)

open NearLeg (width)
open Critical (slidingConstant slidingConstant_pos)

variable {α B ρ : ℝ}

theorem outer (L : ℕ) (hα : 0 < α) (hB : 0 < B) (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ β : Band,
      Charge.Regular (X β) (1+α) B (2^j) → ∀ y ∈ box (L * 2^j), ∀ v : Site,
      (2 : ℝ)^j ≤ ‖y‖ → (2 : ℝ)^j ≤ ‖v‖ →
        Bridge.fourPoint (XY.freeState β) 0 0 y v / twoPoint (XY.freeState β) y ≤
          C * width (XY.freeState β) ρ j := by
  obtain ⟨c, hc, hl⟩ := multiple L hα hB
  obtain ⟨Z, hZ, hu⟩ := Ratio.Window.uniform hρ hr
  have hz := zero_lt_one.trans_le hZ
  have hs := slidingConstant_pos
  refine ⟨Z * slidingConstant / c, by positivity, ?_⟩
  filter_upwards [hl] with j hj β h y hy v hyr hvr
  have hν := Active.band β
  have hm := hj β h y hy
  have hk := Ratio.Mark.one_leg hν hZ (hu β) (le_refl j) (x := 0) (u := y) (v := v)
    (by simpa only [dist_zero_left, Nat.cast_pow, Nat.cast_two] using hyr)
    (by simpa only [dist_zero_left, Nat.cast_pow, Nat.cast_two] using hvr)
  rw [div_le_iff₀ (hν.twoPoint_pos y)]
  refine hk.trans ?_
  have hw := hν.width_pos ρ j
  exact le_trans (le_of_eq (by field_simp :
    Z * slidingConstant * A (XY.freeState β) (2^j) * width (XY.freeState β) ρ j =
      Z * slidingConstant / c * width (XY.freeState β) ρ j *
        (c * A (XY.freeState β) (2^j)))) (mul_le_mul_of_nonneg_left hm (by positivity))

theorem background (L : ℕ) (hα : 0 < α) (hB : 0 < B) (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ β : Band,
      Charge.Regular (X β) (1+α) B (2^j) → ∀ y ∈ box (L * 2^j), ∀ v : Site,
      (2 : ℝ)^j ≤ ‖y‖ → (2 : ℝ)^j ≤ ‖v‖ →
        Bridge.background (XY.freeState β) y 0 v ≤ C * width (XY.freeState β) ρ j := by
  obtain ⟨C, hc, hh⟩ := outer L hα hB hρ hr
  refine ⟨C, hc, ?_⟩
  filter_upwards [hh] with j hj β h y hy v h₁ h₂
  rw [Bridge.background, Bridge.fourPoint_comm_right]
  exact hj β h y hy v h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer
end
