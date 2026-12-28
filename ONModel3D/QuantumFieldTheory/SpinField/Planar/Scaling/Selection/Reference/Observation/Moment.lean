module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Word
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Joint moments against unbounded exterior tests and mean-square
approximation of the local magnetic words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation

open MeasureTheory Filter
open NonGaussian.Pairing (IntegrableWords)
open scoped Topology

variable {μ : FieldLaw 2} (h : IntegrableWords μ) (u v : List (SpinTest 2))

def moment (μ : FieldLaw 2) (u v : List (SpinTest 2)) (ε : ℝ) :=
  ∫ ω, word 0 u ω * word ε v ω ∂μ.toMeasure

theorem dominates_product (ε : ℝ) (ω : Field 2) :
    ‖word 0 u ω * word ε v ω‖ ≤ ‖word 0 (u ++ v) ω‖ := by
  rw [append, norm_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (dominates ε v ω) (norm_nonneg _)

include h

theorem integrable_product (ε : ℝ) :
    Integrable (fun ω => word 0 u ω * word ε v ω) μ.toMeasure :=
  (integrable h (u ++ v)).mono
    ((continuous_word 0 u).mul (continuous_word ε v)).aestronglyMeasurable
    (.of_forall (dominates_product u v ε))

theorem continuous_moment : Continuous (moment μ u v) := by
  refine continuous_iff_continuousAt.mpr fun ε => ?_
  exact tendsto_integral_filter_of_dominated_convergence (fun ω => ‖word 0 (u ++ v) ω‖)
    (.of_forall fun t => (integrable_product h u v t).aestronglyMeasurable)
    (.of_forall fun t => .of_forall (dominates_product u v t))
    (integrable h (u ++ v)).norm
    (.of_forall fun ω => ((continuous_parameter v ω).tendsto ε).const_mul (word 0 u ω))

/-- The original probability measure is used also for the approximants. -/
theorem square :
    Tendsto (fun ε : ℝ => ∫ ω, (word ε u ω - word 0 u ω)^2 ∂μ.toMeasure)
      (𝓝 0) (𝓝 0) := by
  have hi := (integrable h (u ++ u)).norm.const_mul (4 : ℝ)
  have hb (ε : ℝ) (ω : Field 2) :
      ‖(word ε u ω - word 0 u ω)^2‖ ≤ 4 * ‖word 0 (u ++ u) ω‖ := by
    rw [norm_pow, append, norm_mul]
    have he := (norm_sub_le (word ε u ω) (word 0 u ω)).trans
      (add_le_add_left (show ‖word ε u ω‖ ≤ ‖word 0 u ω‖ from dominates ε u ω) _)
    exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (by ring)
  have he := tendsto_integral_filter_of_dominated_convergence
    (F := fun t ω => (word t u ω - word 0 u ω)^2) (f := fun _ => (0:ℝ)) (l := 𝓝 (0:ℝ))
    _ (.of_forall fun t => (((continuous_word t u).sub (continuous_word 0 u)).pow 2).aestronglyMeasurable)
    (.of_forall fun t => .of_forall (hb t)) hi
    (.of_forall fun ω => by
      simpa using (((continuous_parameter u ω).tendsto 0).sub_const (word 0 u ω)).pow 2)
  simpa using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation
