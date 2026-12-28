module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Basic
import Mathlib.Tactic.Ring

/-! The two leading coefficients and a continuous remainder for a
finite product of linear readouts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica

open MeasureTheory Filter Finset StatisticalMechanics
open Magnetic Magnetic.Joint
open scoped ENNReal Topology

variable {k : ℕ}

/-- The coefficient of degree two in a scalar product expansion. -/
def quadratic (s : Finset (Fin k)) (u : Fin k → ℝ) :=
  ((∑ i ∈ s, u i)^2 - ∑ i ∈ s, (u i)^2) / 2

theorem quadratic_insert (s : Finset (Fin k)) {i : Fin k} (hi : i ∉ s)
    (u : Fin k → ℝ) :
    quadratic (insert i s) u = quadratic s u + u i * (∑ j ∈ s, u j) := by
  simp only [quadratic, sum_insert hi]
  ring

theorem quadratic_continuous (s : Finset (Fin k)) :
    Continuous (quadratic s) := by
  unfold quadratic
  fun_prop

theorem expansion (s : Finset (Fin k)) :
    ∃ F : (Fin k → ℝ) × ℝ → ℝ, Continuous F ∧
      ∀ (u : Fin k → ℝ) (t : ℝ),
        ∏ i ∈ s, (1 + t * u i) =
          1 + t * (∑ i ∈ s, u i) + t^2 * (quadratic s u + t * F (u,t)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuous_const, fun _ _ => by simp [quadratic]⟩
  | @insert i s hi ih =>
    obtain ⟨F,hF,he⟩ := ih
    refine ⟨fun p => p.1 i * quadratic s p.1 + (1 + p.2 * p.1 i) * F p, ?_, ?_⟩
    · have hq := quadratic_continuous s
      fun_prop
    · intro u t
      rw [prod_insert hi, he, sum_insert hi, quadratic_insert s hi]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Replica
end
