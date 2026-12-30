module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Direction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The logarithmic length factor is exactly the three-point
direction. A positive smoothing gives an explicit formula valid even
when the path passes through infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def localTerm (ρ : ℝ) (q : Point 2) (u : ℝ) := 1 + ρ * (1 + u ^ 2 * quadratic q)

def mixedTerm (ρ : ℝ) (q z : Point 2) (u : ℝ) :=
  denominator q z u + ρ * (1 + u ^ 2 * quadratic q) * (1 + quadratic z)

theorem localTerm_pos {ρ : ℝ} (hρ : 0 ≤ ρ) (q : Point 2) (u : ℝ) : 0 < localTerm ρ q u := by
  have h := quadratic_nonneg q
  unfold localTerm
  positivity

theorem mixedTerm_pos {ρ : ℝ} (hρ : 0 < ρ) (q z : Point 2) (u : ℝ) : 0 < mixedTerm ρ q z u := by
  have h := quadratic_nonneg q
  have h' := quadratic_nonneg z
  exact add_pos_of_nonneg_of_pos (denominator_nonneg q z u) (by positivity)

variable {ρ : ℝ} {q z : Point 2} {u : ℝ}

private theorem center_log (hρ : 0 ≤ ρ) (z : Point 2) :
    chordLog ρ 0 z = log (1 + ρ * (1 + quadratic z)) - log (1 + quadratic z) - log (1 + ρ) := by
  have h := quadratic_nonneg z
  have he : 1 - chord 0 z / (4 * (1 + ρ)) =
      (1 + ρ * (1 + quadratic z)) / ((1 + quadratic z) * (1 + ρ)) := by
    rw [chord_origin]
    unfold quadratic
    field_simp
    ring
  rw [chordLog, he, log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  ring

private theorem pair_log (hρ : 0 ≤ ρ) (hh : 0 < mixedTerm ρ q z u) :
    chordLog ρ z (u • q) =
      log (mixedTerm ρ q z u) - log (1 + quadratic (u • q)) - log (1 + quadratic z) -
        log (1 + ρ) := by
  have h := quadratic_nonneg (u • q)
  have h' := quadratic_nonneg z
  have he : 1 - chord z (u • q) / (4 * (1 + ρ)) = mixedTerm ρ q z u /
      ((1 + quadratic (u • q)) * (1 + quadratic z) * (1 + ρ)) := by
    rw [mixedTerm, denominator_eq, ← quadratic_smul, Cap.chord_comm z (u • q)]
    field_simp
    ring
  rw [chordLog, he, log_div hh.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)]
  ring

theorem direction_eq (hρ : 0 ≤ ρ) (hh : 0 < mixedTerm ρ q z u) :
    Cap.direction ρ z (u • q) =
      log (localTerm ρ q u) + log (1 + ρ * (1 + quadratic z)) -
        log (mixedTerm ρ q z u) - log (1 + ρ) := by
  rw [Cap.direction, center_log hρ, center_log hρ, pair_log hρ hh, quadratic_smul, localTerm]
  ring

theorem direction_zero (h : 0 < denominator q z u) :
    Cap.direction 0 z (u • q) = -log (denominator q z u) := by
  have he : mixedTerm 0 q z u = denominator q z u := by simp [mixedTerm]
  rw [direction_eq le_rfl (by rwa [he]), he]
  simp [localTerm]

theorem direction_one (h : 0 < denominator q z 1) :
    Cap.direction 0 z q = log ((denominator q z 1)⁻¹) := by
  simpa only [one_smul, log_inv] using direction_zero h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
