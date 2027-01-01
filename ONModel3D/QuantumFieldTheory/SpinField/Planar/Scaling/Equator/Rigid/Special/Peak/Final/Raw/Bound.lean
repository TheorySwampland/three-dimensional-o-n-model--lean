module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The size of the averaged test and its Lipschitz constant are
independent of the physical sensor width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

namespace Tile

def TestBound (L C : ℝ) :=
  ∀ {P : Tile} {B : ℝ} {q : Point 2}, P.Regular B L q → ∀ z : Point 2, ‖z‖ ≤ 1 →
    (∀ x, |P.test z x| ≤ C) ∧
    ∀ x y, |P.test z x-P.test z y| ≤ C*(P.side*P.speed)⁻¹*‖x-y‖

theorem test_bound (L : ℝ) : ∃ C ≥ (1:ℝ), TestBound L C := by
  obtain ⟨C,hC,hf⟩ := uniform_form
  obtain ⟨D,hD,hw⟩ := uniform_weight
  let S := closedBall (0:Point 2) 768
  let A := max 1 (max (8*C*volume.real S) (cost C D L*volume.real S))
  have h₁ : 8*C*volume.real S ≤ A := (le_max_left ..).trans (le_max_right ..)
  have h₂ : cost C D L*volume.real S ≤ A := (le_max_right ..).trans (le_max_right ..)
  refine ⟨A,le_max_left ..,?_⟩
  intro P B q e z hz
  have he (x : Point 2) : P.test z x = ∫ p in S, P.body z x p := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_).symm
    exact e.body_zero (le_of_not_ge (by simpa only [S,mem_closedBall,dist_zero_right] using hp)) _ _
  constructor
  · intro x
    rw [he,← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top ?_).trans h₁
    intro p _
    rw [Real.norm_eq_abs]
    exact e.transverse_bound (zero_le_one.trans hC) hf hz (x-P.width • p) p
  intro x y
  have hs := e.positive
  have ht := e.fast
  rw [he,he,← integral_sub (e.body_integrable hz x).integrableOn
    (e.body_integrable hz y).integrableOn,← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const
    (C := cost C D L/(P.side*P.speed)*‖x-y‖) measure_closedBall_lt_top ?_).trans ?_
  · intro p _
    rw [Real.norm_eq_abs]
    have h := e.transverse_diff (zero_le_one.trans hC) (zero_le_one.trans hD) hf hw hz
      (x-P.width • p) (y-P.width • p) p
    rw [sub_sub_sub_cancel_right] at h
    exact h
  exact le_trans (le_of_eq (by unfold S; ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ (by positivity :
      0 ≤ (P.side*P.speed)⁻¹)) (norm_nonneg (x-y)))

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
