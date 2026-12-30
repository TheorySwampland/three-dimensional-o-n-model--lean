module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Area
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The chord is symmetric. Except for one null point it is
strictly less than the squared diameter, uniformly in the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open Stress.Geometry (radius_pos radius_smul radius_neg)

variable {p q : Point 2}

theorem chord_comm (p q : Point 2) : chord p q = chord q p := by
  rw [chord, chord, ← neg_sub q p, radius_neg, mul_comm (1 + radius p ^ 2 / 4)]

theorem chord_self (p : Point 2) : chord p p = 0 := by simp [chord, radius]

theorem chord_positive (h : p ≠ q) : 0 < chord p q :=
  div_pos (sq_pos_of_pos (radius_pos (sub_ne_zero.mpr h))) (by positivity)

theorem measurable_chord : Measurable (fun a : Point 2 × Point 2 => chord a.1 a.2) := by
  have h := Stress.Geometry.continuous_radius.measurable
  unfold chord
  exact ((h.comp (measurable_fst.sub measurable_snd)).pow_const (2 : ℕ)).div
    ((measurable_const.add (((h.comp measurable_fst).pow_const (2 : ℕ)).div_const _)).mul
      (measurable_const.add (((h.comp measurable_snd).pow_const (2 : ℕ)).div_const _)))

theorem opposite_origin (q : Point 2) : 1 - chord 0 q / 4 = (1 + quadratic q)⁻¹ := by
  rw [chord_origin, quadratic]
  field_simp
  ring

theorem chord_lt (q : Point 2) : chord 0 q < 4 := by
  have h : 0 < 1 - chord 0 q / 4 := by
    rw [opposite_origin]
    exact inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg q))
  linarith only [h]

theorem chord_range (p : Point 2) : ∀ᵐ q ∂area, chord p q ∈ Ioo (0 : ℝ) 4 := by
  by_cases hp : p = 0
  · subst p
    filter_upwards [area.ae_ne 0] with q hq
    exact ⟨chord_positive hq.symm, chord_lt q⟩
  obtain ⟨a, ha, he⟩ := turn_origin hp
  filter_upwards [area.ae_ne a, area.ae_ne p] with q hq hq'
  refine ⟨chord_positive hq'.symm, ?_⟩
  rw [← he, ← turn_twice a q, chord_turn ha.symm (turn_ne hq)]
  exact chord_lt _

theorem chord_pole (hp : p ≠ 0) : chord (turn p 0) p = 4 := by
  have hr := radius_pos hp
  have hf : 0 < Equator.Quiet.Sphere.factor p 0 := Equator.Quiet.Sphere.factor_pos hp.symm
  have h₁ : turn p 0 = -((4 / radius p ^ 2) • p) := by
    have he : -Equator.Quiet.Sphere.factor p 0 + 1 = -(4 / radius p ^ 2) := by
      rw [Equator.Quiet.Sphere.factor, zero_sub, radius_neg]
      field_simp
      ring
    rw [← neg_smul, ← he, add_smul, one_smul, neg_smul, turn_affine, zero_sub, smul_neg]
  have h₂ : turn p 0 - p = Equator.Quiet.Sphere.factor p 0 • (0 - p) := by
    rw [turn_affine, add_sub_cancel_right]
  rw [chord, h₂, radius_smul hf.le, zero_sub, radius_neg, h₁, radius_neg,
    radius_smul (by positivity), Equator.Quiet.Sphere.factor, zero_sub, radius_neg]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
