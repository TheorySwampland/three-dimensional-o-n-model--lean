module

public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Tactic.Ring

/-! Data processing for total variation, ising-ii/random.md, lines 32
and 112–114. The common part from a Hahn decomposition stays below
both measures after application of the same Markov kernel. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open MeasureTheory ProbabilityTheory

theorem tvDist_comp_le {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (K : Kernel X Y) [IsMarkovKernel K] (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    tvDist (K ∘ₘ P) (K ∘ₘ Q) ≤ tvDist P Q := by
  have hm {μ ν : Measure X} (h : μ ≤ ν) : K ∘ₘ μ ≤ K ∘ₘ ν := by
    refine Measure.le_iff.mpr fun A hA => ?_
    rw [Measure.bind_apply hA K.aemeasurable, Measure.bind_apply hA K.aemeasurable]
    exact lintegral_mono' h le_rfl
  obtain ⟨S, hS⟩ := exists_isHahnDecomposition P Q
  let R := P.restrict S + Q.restrict Sᶜ
  have hp : R ≤ P := (add_le_add le_rfl hS.ge_on_compl).trans_eq
    (Measure.restrict_add_restrict_compl hS.measurableSet)
  have hq : R ≤ Q := (add_le_add hS.le_on le_rfl).trans_eq
    (Measure.restrict_add_restrict_compl hS.measurableSet)
  have hu (μ : Measure X) : (K ∘ₘ μ).real Set.univ = μ.real Set.univ := by
    rw [Measure.real, Measure.comp_apply_univ, Measure.real]
  refine (tvDist_triangle (K ∘ₘ P) (K ∘ₘ R) (K ∘ₘ Q)).trans_eq ?_
  rw [tvDist_of_ge (hm hp), tvDist_of_le (hm hq), hu, hu, hu, hS.tvDist_eq]
  unfold R
  rw [measureReal_add_apply, measureReal_restrict_apply_univ, measureReal_restrict_apply_univ,
    ← measureReal_add_measureReal_compl (μ := P) hS.measurableSet,
    ← measureReal_add_measureReal_compl (μ := Q) hS.measurableSet]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
