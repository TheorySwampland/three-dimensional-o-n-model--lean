module

public import ONModel3D.StatisticalMechanics.CenterPlane.Known

/-! A bounded plane-measurable version of the single-bond ratio in
center-plane/diamond.md, lines 14–24. Its definition off the full-measure
comparison set is immaterial for the weighted measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterPlane

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {k l : Fin 3} {D : Finset Site} {x : Site}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}
variable {I : Set Site} {Z : SpinConfiguration N → ℝ}

structure Ratio (N : ℕ+) (k : Fin 3) where
  val : SpinConfiguration N → ℝ
  observed_val : Measurable[observed N (plane k)] val
  bound : ∀ σ, val σ ∈ Set.Icc 0 1

namespace Ratio

variable (z : Ratio N k)

theorem measurable : Measurable z.val :=
  z.observed_val.mono (observed_le N _) le_rfl

theorem depends : DependsOn z.val (plane k) :=
  dependsOn_of_observed z.observed_val

theorem integrable (μ : ProbabilityMeasure (SpinConfiguration N)) : Integrable z.val μ.toMeasure := by
  refine (integrable_const (1:ℝ)).mono' z.measurable.aestronglyMeasurable
    (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (z.bound σ).1]
  exact (z.bound σ).2

def law (ν : ProbabilityMeasure (SpinConfiguration N)) : Measure (SpinConfiguration N) :=
  ν.toMeasure.withDensity fun σ => ENNReal.ofReal (z.val σ)

instance (ν : ProbabilityMeasure (SpinConfiguration N)) : IsFiniteMeasure (z.law ν) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (z.integrable ν)
    (Eventually.of_forall fun σ => (z.bound σ).1)]
  exact ENNReal.ofReal_ne_top

theorem integral_law (ν : ProbabilityMeasure (SpinConfiguration N))
    (F : SpinConfiguration N → ℝ) :
    (∫ σ, F σ ∂z.law ν) = ∫ σ, F σ * z.val σ ∂ν.toMeasure := by
  rw [law,integral_withDensity_eq_integral_toReal_smul z.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with σ
  rw [ENNReal.toReal_ofReal (z.bound σ).1,smul_eq_mul,mul_comm]

def unit (N : ℕ+) (k : Fin 3) : Ratio N k :=
  ⟨fun _ => 1,measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩

theorem unit_law (ν : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3) :
    (unit N k).law ν = ν.toMeasure := by
  simp [unit,law]

def quotient (μ ν : ProbabilityMeasure (SpinConfiguration N)) (k : Fin 3)
    (F : C(SpinConfiguration N,ℝ)) : Ratio N k where
  val σ := max 0 (min 1 (predict μ k F σ / predict ν k F σ))
  observed_val := measurable_const.max (measurable_const.min
    ((measurable_predict μ k F).div (measurable_predict ν k F)))
  bound _ := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

end Ratio

theorem Comparison.ratio_matches (c : Comparison β k μ ν) (hx : x ∈ plane k) (u : Rot N) :
    let F := normalWeight β k x u
    Matches μ ν k (Ratio.quotient μ ν k F).val F := by
  let F := normalWeight β k x u
  have hp : ∀ᵐ σ ∂μ.toMeasure, 0 < predict μ k F σ :=
    condExp_pos_of_continuous (μ := μ) (plane k) F (normalWeight_pos _ _ _ _)
  filter_upwards [hp,c.normal_le hx u] with σ hσ hs
  change predict μ k F σ ≤ predict ν k F σ at hs
  have hq := hσ.trans_le hs
  change _ = max 0 (min 1 (predict μ k F σ / predict ν k F σ)) * predict ν k F σ
  rw [min_eq_right ((div_le_one hq).mpr hs),max_eq_right (div_pos hσ hq).le,
    div_mul_cancel₀ _ hq.ne']

end QFTModel.ONModel3D.StatisticalMechanics.CenterPlane
end
