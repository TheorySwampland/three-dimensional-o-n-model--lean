module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Endpoint
import Mathlib.Tactic

/-! Forward and inverse changes of the radial weights give a two-sided comparison for the field free energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
open Activation (fieldLaw fieldFactor fieldFactor_pos)

variable {m : ℝ}

theorem zero_lower (N : ℕ+) (β : ℝ) (q : Site →+ T) (h : ℝ) (hm : 0 < m) :
    Real.log (Phi N (h * Fintype.card T * m)) - Real.log (fieldFactor β q (0 : Fin N) h) ≤
      |h * Fintype.card T| / m * radialError (torusLaw N β q).toMeasure m := by
  let H := h * Fintype.card T
  let z := fieldFactor β q (0 : Fin N) h
  have hz : 0 < z := fieldFactor_pos β q 0 h
  have hc : Continuous (fun x => Phi N (H*x) / z) :=
    ((continuous_Phi N).comp (continuous_const.mul continuous_id)).div_const _
  refine radial_test _ hc ?_ ?_
  · rw [integral_div, ← factor_radial N β q h]
    exact div_self hz.ne'
  intro x hx
  have hl := log_Phi_le N (H*m) (H*x)
  rw [abs_sub_comm] at hl
  have he := hl.trans (radial_difference hm H hx)
  change Real.log (Phi N (H*m)) - Real.log z + 1 ≤ Phi N (H*x) / z + |H| / m * |x^2 - m^2|
  linarith only [he, log_tangent (Phi_pos N (H*x)) hz]

theorem field_upper (N : ℕ+) (β : ℝ) (q : Site →+ T) (h : ℝ) (hm : 0 < m) :
    Real.log (fieldFactor β q (0 : Fin N) h) - Real.log (Phi N (h * Fintype.card T * m)) ≤
      |h * Fintype.card T| / m * radialError (fieldLaw β q (0 : Fin N) h).toMeasure m := by
  let H := h * Fintype.card T
  let z := fieldFactor β q (0 : Fin N) h
  have hz : 0 < z := fieldFactor_pos β q 0 h
  have hc : Continuous (fun x => z / Phi N (H*x)) :=
    continuous_const.div₀ ((continuous_Phi N).comp (continuous_const.mul continuous_id))
      (fun _ => (Phi_pos _ _).ne')
  refine radial_test _ hc ?_ ?_
  · rw [field_radial N β q h hc]
    simp only [H, div_mul_cancel₀ _ (Phi_pos N _).ne', integral_const, probReal_univ, one_smul]
    exact div_self hz.ne'
  intro x hx
  have he := (log_Phi_le N (H*x) (H*m)).trans (radial_difference hm H hx)
  change Real.log z - Real.log (Phi N (H*m)) + 1 ≤ z / Phi N (H*x) + |H| / m * |x^2 - m^2|
  linarith only [he, log_tangent hz (Phi_pos N (H*x))]

theorem factor_error (N : ℕ+) (β : ℝ) (q : Site →+ T) (h : ℝ) (hm : 0 < m) :
    |Real.log (fieldFactor β q (0 : Fin N) h) - Real.log (Phi N (h * Fintype.card T * m))| ≤
      |h * Fintype.card T| / m * max (radialError (torusLaw N β q).toMeasure m)
        (radialError (fieldLaw β q (0 : Fin N) h).toMeasure m) := by
  have hn : 0 ≤ |h * Fintype.card T| / m := by positivity
  rw [abs_le, neg_le, neg_sub]
  exact ⟨(zero_lower N β q h hm).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hn),
    (field_upper N β q h hm).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hn)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
