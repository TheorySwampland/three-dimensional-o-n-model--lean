module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.LogRatio
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Chord
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Variational
import Mathlib.Tactic.Positivity

/-! The normalized log ratio in os/vector/patch.md, line 56. Its two
expectations control the conditional entropy test on the observed angles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (Record)

variable {N : ℕ+} {i j : Fin N} {B D Λ : Finset Site} {β : ℝ}

def observedDensity (hij : i ≠ j) (β : ℝ) (g : B ⊆ D) (U : Record i j) :
    C(↥B → Circle,ℝ) :=
  marginalMap g (angularDensity hij β D U)

theorem observedDensity_pos (hij : i ≠ j) (β : ℝ) (g : B ⊆ D) (U : Record i j)
    (z : ↥B → Circle) : 0 < observedDensity hij β g U z :=
  marginalMap_pos g (angularDensity_pos hij β D U) z

theorem continuous_observedDensity (hij : i ≠ j) (β : ℝ) (g : B ⊆ D) :
    Continuous (observedDensity hij β g) :=
  (continuous_marginalMap g).comp (continuous_angularDensity hij β D)

theorem logChord_observedDensity (hij : i ≠ j) (β : ℝ) (g : B ⊆ D) (U : Record i j) :
    LogChord (6 * |β|) (observedDensity hij β g U) :=
  LogChord.marginalMap (abs_log_angularDensity_sub hij β D U) g (angularDensity_pos hij β D U)

theorem integral_observedDensity (hij : i ≠ j) (β : ℝ) (g : B ⊆ D) (U : Record i j)
    (F : C(↥B → Circle,ℝ)) :
    (∫ z, F z * observedDensity hij β g U z ∂XY.product (↥B)) =
      alignedMean β D (Amplitude.length U) (pull g F) :=
  (integral_marginal g (angularDensity hij β D U) F).trans
    (integral_angularDensity hij β D U (pull g F))

theorem integral_observedDensity_one (hij : i ≠ j) (β : ℝ) (g : B ⊆ D) (U : Record i j) :
    (∫ z, observedDensity hij β g U z ∂XY.product (↥B)) = 1 := by
  have he := integral_observedDensity hij β g U (ContinuousMap.const _ 1)
  rw [show pull g (ContinuousMap.const _ 1) = ContinuousMap.const _ 1 from rfl] at he
  simpa only [ContinuousMap.const_apply, one_mul, alignedMean, angular_const, integral_const,
    probReal_univ, one_smul] using he

def witness (hij : i ≠ j) (β : ℝ) (g : B ⊆ D) (h : B ⊆ Λ) (U : Record i j) :
    C(↥B → Circle,ℝ) :=
  ratioTest β (observedDensity hij β g U) (observedDensity hij β h U)
    (observedDensity_pos hij β g U) (observedDensity_pos hij β h U)

theorem continuous_witness (hij : i ≠ j) (β : ℝ) (g : B ⊆ D) (h : B ⊆ Λ) :
    Continuous (witness hij β g h) :=
  continuous_ratioTest_param β (continuous_observedDensity hij β g)
    (continuous_observedDensity hij β h) (observedDensity_pos hij β g) (observedDensity_pos hij β h)

theorem unitTest_witness (hij : i ≠ j) (hβ : 0 < β) (g : B ⊆ D) (h : B ⊆ Λ)
    (U : Record i j) : UnitTest B (witness hij β g h U) :=
  unitTest_ratioTest hβ (observedDensity_pos hij β g U) (observedDensity_pos hij β h U)
    (logChord_observedDensity hij β g U) (logChord_observedDensity hij β h U)

theorem conditional_entropy (hij : i ≠ j) (hβ : 0 < β) (g : B ⊆ D) (h : B ⊆ Λ)
    (U : Record i j) (H : C(↥B → Circle,ℝ)) :
    alignedMean β D (Amplitude.length U) (pull g H) -
      Real.log (alignedMean β Λ (Amplitude.length U)
        (pull h ⟨fun z => Real.exp (H z), H.continuous.rexp⟩)) ≤
      12 * |β| * |alignedMean β D (Amplitude.length U) (pull g (witness hij β g h U)) -
        alignedMean β Λ (Amplitude.length U) (pull h (witness hij β g h U))| := by
  rw [← integral_observedDensity hij β g U, ← integral_observedDensity hij β h U,
    ← integral_observedDensity hij β g U, ← integral_observedDensity hij β h U]
  refine (entropy_test_le (XY.product (↥B)) _ _ (observedDensity_pos hij β g U)
    (observedDensity_pos hij β h U) (integral_observedDensity_one hij β g U)
    (integral_observedDensity_one hij β h U) H).trans ?_
  have ht : 0 < 12 * |β| := by positivity
  simp only [witness, ratioTest_apply, div_mul_eq_mul_div, integral_div]
  rw [← sub_div, abs_div, abs_of_pos ht, mul_div_cancel₀ _ ht.ne']
  exact le_abs_self _

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
end
