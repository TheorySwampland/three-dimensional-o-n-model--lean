module

public import ONModel3D.StatisticalMechanics.Translation
public import MaximalCorrelation.Covariance
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Unique
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Decay of the variance of a translated observable averaged over a
cube, continuity/scalar-phase §5.2, equation (17). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter MeasureTheory ProbabilityTheory XY.Current
open QFTInfra.LatticeMaximalCorrelation (covariance_comp covariance_sq_le)
open scoped Topology

variable {μ : ProbabilityMeasure (SpinConfiguration 1)}

def testMean (B : C(SpinConfiguration 1, ℝ)) (r : ℕ) (σ : SpinConfiguration 1) : ℝ :=
  (∑ z ∈ box r, B (shift z σ)) / ((box r).card : ℝ)

theorem continuous_testMean (B : C(SpinConfiguration 1, ℝ)) (r : ℕ) :
    Continuous (testMean B r) :=
  (continuous_finsetSum _ fun z _ => B.continuous.comp (continuous_shift z)).div_const _

private theorem average_scaled {G : Site → ℝ} {C : ℝ} (hp : 0 < C)
    (hb : ∀ z, |G z| ≤ C) (hg : Tendsto G cofinite (𝓝 0)) :
    Tendsto (fun r => pairAverage G (box r)) atTop (𝓝 0) := by
  have h (z) : |G z / C| ≤ 1 := by
    rw [abs_div, abs_of_pos hp]
    exact (div_le_one hp).mpr (hb z)
  have ht := (tendsto_box_pairAverage h (by simpa using hg.div_const C)).mul_const C
  rw [zero_mul] at ht
  refine ht.congr fun r => ?_
  simp only [pairAverage, ← Finset.sum_div]
  rw [div_right_comm, div_mul_cancel₀ _ hp.ne']

theorem tendsto_testMean_variance (ht : IsTranslationInvariant μ)
    (B : C(SpinConfiguration 1, ℝ))
    (hc : Tendsto (fun z : Site => covariance (⇑B) (fun σ => B (shift z σ)) μ.toMeasure)
      cofinite (𝓝 0)) :
    Tendsto (fun r => variance (testMean B r) μ.toMeasure) atTop (𝓝 0) := by
  let G (z : Site) := covariance (⇑B) (fun σ => B (shift z σ)) μ.toMeasure
  let X (z : Site) (σ : SpinConfiguration 1) := B (shift z σ)
  have hB : MemLp (⇑B) 2 μ.toMeasure :=
    B.continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hX (z : Site) : MemLp (X z) 2 μ.toMeasure := hB.comp_measurePreserving (ht z)
  have he (x y : Site) : covariance (X x) (X y) μ.toMeasure = G (y-x) := by
    have hxy : X y = X (y-x) ∘ shift x := by
      funext σ
      refine congrArg B (funext fun i => ?_)
      change σ (y+i) = σ (x+(y-x+i))
      rw [← add_assoc, add_sub_cancel]
    rw [hxy]
    exact covariance_comp (ht x) hB (hX _)
  have hb (z : Site) : |G z| ≤ variance (⇑B) μ.toMeasure + 1 := by
    have hv : variance (X z) μ.toMeasure = variance (⇑B) μ.toMeasure := by
      rw [← covariance_self (hX z).aemeasurable, ← covariance_self hB.aemeasurable]
      exact covariance_comp (ht z) hB hB
    have h := covariance_sq_le hB (hX z)
    rw [hv, ← sq] at h
    exact (le_of_sq_le_sq ((sq_abs _).le.trans h) (variance_nonneg _ _)).trans
      (le_add_of_nonneg_right zero_le_one)
  have hp : 0 < variance (⇑B) μ.toMeasure + 1 :=
    add_pos_of_nonneg_of_pos (variance_nonneg _ _) zero_lt_one
  refine (average_scaled hp hb hc).congr fun r => ?_
  have hm := (continuous_testMean B r).measurable.aemeasurable (μ := μ.toMeasure)
  rw [← covariance_self hm]
  unfold testMean
  rw [covariance_fun_div_left, covariance_fun_div_right,
    covariance_fun_sum_fun_sum' (X := X) (Y := X) (fun i _ => hX i) (fun j _ => hX j)]
  simp only [he, pairAverage, div_div, sq]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
end
