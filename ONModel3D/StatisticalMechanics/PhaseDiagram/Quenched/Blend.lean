module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Marks
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A finite mixture of the normalized laws at fixed marks, as in
continuity/quenched.md, lines 37–49. The weights depend only on the
independent marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory
open scoped Classical Topology NNReal

structure Valid (s : ℝ) (c : Fin 3 → ℝ) : Prop where
  nonneg : 0 ≤ s
  coeff : ∀ j, 0 ≤ c j
  total : s * (∑ j, c j) ≤ 1

variable {s : ℝ} {c : Fin 3 → ℝ}

theorem eventually_valid (hc : ∀ j, 0 ≤ c j) : ∀ᶠ s : ℝ in 𝓝[>] 0, Valid s c := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := ht.mul_const (∑ j, c j)
  rw [zero_mul] at hu
  filter_upwards [self_mem_nhdsWithin,hu.eventually_le_const zero_lt_one] with s hs hle
  exact ⟨(show 0 < s from hs).le,hc,hle⟩

variable {Ω T : Type} [MeasurableSpace Ω] [Fintype T]

def blend (h : Valid s c) (P : (T → Option (Fin 3)) → ProbabilityMeasure Ω) :
    ProbabilityMeasure Ω :=
  ⟨∑ ω, (mass s c ω).toNNReal • (P ω).toMeasure, by
    constructor
    rw [sum_apply]
    simp only [smul_apply,measure_univ,← Finset.sum_smul]
    rw [← Real.toNNReal_sum_of_nonneg (fun ω _ => mass_nonneg h.nonneg h.coeff h.total ω),
      sum_mass,Real.toNNReal_one,one_smul]⟩

theorem integral_blend [TopologicalSpace Ω] [CompactSpace Ω] [OpensMeasurableSpace Ω]
    (h : Valid s c) (P : (T → Option (Fin 3)) → ProbabilityMeasure Ω)
    {F : Ω → ℝ} (hf : Continuous F) :
    (∫ x, F x ∂(blend h P).toMeasure) =
      ∑ ω, mass s c ω * ∫ x, F x ∂(P ω).toMeasure := by
  change (∫ x, F x ∂(∑ ω, (mass s c ω).toNNReal • (P ω).toMeasure)) = _
  rw [integral_finsetSum_measure (fun _ _ =>
    hf.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [integral_smul_nnreal_measure,NNReal.smul_def,
    Real.coe_toNNReal _ (mass_nonneg h.nonneg h.coeff h.total ω),smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
