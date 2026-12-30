module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Geometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The chordal variation of a squared distance can be estimated
in the chart centered at the fixed argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {p x y : Point 2}

private theorem difference (x y : Point 2) :
    |radius x - radius y| ≤ radius (x - y) := by
  simp only [← Stress.Geometry.interaction_radius, Collision.radius_eq_length,
    NonGaussian.Harmonic.Magnetic.length, WithLp.toLp_sub]
  exact abs_norm_sub_norm_le ..

private theorem coordinate (x y : Point 2) :
    |chord 0 x - chord 0 y| ≤ 2 * √(chord x y) := by
  let D (v : Point 2) := 1 + radius v ^ 2 / 4
  have hx : 0 < D x := by unfold D; positivity
  have hy : 0 < D y := by unfold D; positivity
  have hd : chord 0 x - chord 0 y =
      (radius x - radius y) * (radius x + radius y) / (D x * D y) := by
    rw [chord_origin, chord_origin]
    unfold quadratic D
    field_simp
    ring
  have hs : (radius x + radius y) ^ 2 ≤ 4 * (D x * D y) := by
    unfold D
    linarith only [sq_nonneg (2 - radius x * radius y / 2)]
  have hn : (radius x - radius y) ^ 2 ≤ radius (x - y) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (difference x y) 2
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (chord_mem _ _).1, hd, div_pow, mul_pow]
  calc
    _ ≤ radius (x - y) ^ 2 * (4 * (D x * D y)) / (D x * D y) ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul hn hs (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    _ = _ := by
      change _ = (2 : ℝ) ^ 2 * (radius (x - y) ^ 2 / (D x * D y))
      field_simp
      norm_num

theorem chord_lipschitz (hx : chord p x < 4) (hy : chord p y < 4) :
    |chord p x - chord p y| ≤ 2 * √(chord x y) := by
  by_cases hp : p = 0
  · rw [hp]
    exact coordinate _ _
  obtain ⟨a, ha, he⟩ := turn_origin hp
  have h₁ : x ≠ a := fun h => hx.ne (by rw [h, ← he, chord_pole ha])
  have h₂ : y ≠ a := fun h => hy.ne (by rw [h, ← he, chord_pole ha])
  have h₃ : turn a p = 0 := by rw [← he, turn_twice]
  have h₄ : p ≠ a := by rw [← he]; exact turn_ne ha.symm
  rw [← chord_turn h₄ h₁, ← chord_turn h₄ h₂, ← chord_turn h₁ h₂, h₃]
  exact coordinate _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
