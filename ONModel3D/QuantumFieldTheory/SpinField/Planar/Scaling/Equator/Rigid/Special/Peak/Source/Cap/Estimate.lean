module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Costs of the omitted caps at both distinguished points.
The second estimate keeps the full contact term at the moving point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {ρ : ℝ} {z q : Point 2}

theorem first_estimate (n : ℝ) (hρ : 0 ≤ ρ) (hq : q ≠ 0) (hz : chord z q < 4) :
    singular (chord 0 q) * |omitted n ρ z q| ≤ 8 * firstBound z q := by
  have hd := (omitted_le n ρ z q).trans (direction_first_bound hρ hz)
  refine (mul_le_mul_of_nonneg_left hd (singular_nonneg _ _)).trans_eq ?_
  rw [firstBound, ← singular_swing (chord_positive hq.symm)]
  ring

private theorem omission (n ρ : ℝ) (z q : Point 2) :
    |omitted n ρ z q - omitted n ρ z z| ≤
      |direction ρ z q - direction ρ z z| + |window n q - window n z| * |direction ρ z z| := by
  have he : omitted n ρ z q - omitted n ρ z z =
      (1 - window n q) * (direction ρ z q - direction ρ z z) -
      (window n q - window n z) * direction ρ z z := by unfold omitted; ring
  have h := window_range n q
  rw [he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h.2)]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ h.1)) le_rfl

private theorem opposite_pole (p q : Point 2) :
    oppositeCost (chord p q) ≤ poleCost (chord p q) := by
  have h := (chord_mem p q).1
  unfold poleCost
  exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))

private theorem joint {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcb : c ≤ b) :
    (√a + √b) * √c ≤ 2 * (a + b) := by
  nlinarith only [sq_nonneg (√a - √c), sq_nonneg (√b - √c), Real.sq_sqrt ha,
    Real.sq_sqrt hb, Real.sq_sqrt hc, hcb, ha, hb]

private theorem combined_bound {C : ℝ} (hC : 0 < C) (hρ : 0 ≤ ρ) (hz : chord z q < 4)
    {n : ℝ} (hw : |window n q - window n z| ≤ C * swing (chord q z) *
      (√(poleCost (chord 0 q)) + √(poleCost (chord 0 z)))) :
    |omitted n ρ z q - omitted n ρ z z| ≤ (8 + 8 * C) * swing (chord z q) *
      (1 + oppositeCost (chord z q) + poleCost (chord 0 q) + poleCost (chord 0 z)) := by
  rw [chord_comm q z] at hw
  let D := 1 + oppositeCost (chord z q) + poleCost (chord 0 q) + poleCost (chord 0 z)
  have hs := swing_nonneg (chord z q)
  have h₁ : |direction ρ z q - direction ρ z z| ≤ 8 * swing (chord z q) * D :=
    (direction_bound hρ hz).trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add le_rfl (opposite_pole 0 q)) (opposite_pole 0 z)) (by positivity))
  have h₂ : (√(poleCost (chord 0 q)) + √(poleCost (chord 0 z))) *
      √(oppositeCost (chord 0 z)) ≤ 2 * D := by
    refine (joint (pole_nonneg _ _) (pole_nonneg _ _) (opposite_nonneg _ _)
      (opposite_pole 0 z)).trans ?_
    unfold D
    linarith only [opposite_nonneg z q]
  have h₃ : |window n q - window n z| * |direction ρ z z| ≤ 8 * C * swing (chord z q) * D := by
    refine (mul_le_mul hw (direction_size hρ z) (abs_nonneg _) (by positivity)).trans ?_
    convert mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 4 * C * swing (chord z q) by positivity)
      using 1 <;> ring
  refine (omission n ρ z q).trans ((add_le_add h₁ h₃).trans_eq ?_)
  unfold D
  ring

theorem second_estimate :
    ∃ C > (0 : ℝ), ∀ n : ℝ, ∀ ρ ≥ (0 : ℝ), ∀ z ≠ 0, ∀ q ≠ 0,
      chord z q ∈ Ioo (0 : ℝ) 4 →
      singular (chord z q) * |omitted n ρ z q - omitted n ρ z z| ≤ C * secondBound z q := by
  obtain ⟨C, hC, hw⟩ := window_modulus
  refine ⟨8 + 8 * C, by positivity, fun n ρ hρ z hz q hq h => ?_⟩
  have he := combined_bound hC hρ h.2 (hw n q hq z hz)
  refine (mul_le_mul_of_nonneg_left he (singular_nonneg _ _)).trans_eq ?_
  rw [secondBound, ← singular_swing h.1]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
