module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Auxiliary
public import Mathlib.MeasureTheory.Measure.Tilted

/-! The normalized conditional law of the fixed-radius angular graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word

open PhaseDiagram MeasureTheory

variable {V E : Type} [Fintype E] (χ : E → XY.Charge V) (A : E → ℝ)

def score (v : E → Circle) (θ : V → Circle) : ℝ :=
  ∑ e, A e * XY.re (χ e θ * v e)

theorem continuous_score (v : E → Circle) : Continuous (score χ A v) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul (XY.realTest (χ e) (v e)).continuous

variable [Fintype V]

def law : Measure (V → Circle) := (XY.product V).tilted (score χ A 1)

theorem integrable_score_exp (v : E → Circle) {μ : Measure (V → Circle)} [IsFiniteMeasure μ] :
    Integrable (fun θ => Real.exp (score χ A v θ)) μ :=
  (continuous_score χ A v).rexp.integrable_of_hasCompactSupport (.of_compactSpace _)

instance probability_law : IsProbabilityMeasure (law χ A) :=
  isProbabilityMeasure_tilted (integrable_score_exp χ A 1)

theorem integral_law (f : (V → Circle) → ℝ) :
    (∫ θ, f θ ∂law χ A) = XY.angleAverage χ A 1 f := by
  rw [law, integral_tilted, XY.angleAverage, XY.partition, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun θ => ?_)
  change (XY.angleWeight χ A 1 θ / ∫ θ, XY.angleWeight χ A 1 θ ∂XY.product V) * f θ = _
  ring

theorem integral_charge (p : XY.Charge V) :
    (∫ θ, XY.re (p θ) ∂law χ A) = XY.fourier χ A p := by
  rw [integral_law, XY.fourier_eq]
  simp only [XY.realTest, ContinuousMap.coe_mk, mul_one]

theorem integral_score {J : Type} [Fintype J] (ξ : J → XY.Charge V) (b : J → ℝ) :
    (∫ θ, score ξ b 1 θ ∂law χ A) = ∑ j, b j * XY.fourier χ A (ξ j) := by
  have hi (j : J) : Integrable (fun θ => b j * XY.re (ξ j θ)) (law χ A) :=
    (continuous_const.mul (XY.continuous_re.comp
      (map_continuous (ξ j)))).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [score, Pi.one_apply, mul_one]
  rw [integral_finsetSum _ fun j _ => hi j]
  simp only [integral_const_mul, integral_charge]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Word
end
