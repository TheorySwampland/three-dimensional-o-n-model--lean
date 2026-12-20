module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Rare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Colour
import Mathlib.MeasureTheory.Integral.Prod

/-! The two independent plus boxes in equation (5) of
continuity/scalar-variance/finite.md, lines 45–57. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.Ising
open QFTModel.ONModel3D.Ising (spinEquiv)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

theorem mismatch_formula (β : ℝ) {l : ℕ} {U : Finset Site} (hu : U ⊆ box l) :
    mismatch (Ising.plusLaw β l) U =
      (∑ σ : BoxConfig l, ∑ τ : BoxConfig l,
        (if (∑ x ∈ U, monomial (atom l x) (multiplySpins σ τ)) ≤ 0 then (1:ℝ) else 0) *
          boltzmann (bonds l) (term l) (fun _ => β) σ * boltzmann (bonds l) (term l) (fun _ => β) τ) /
        (numerator (bonds l) (term l) (fun _ => β) 0)^2 := by
  let A := {p : Spins × Spins | (∑ x ∈ U, (p.1 x).val 0 * (p.2 x).val 0) ≤ 0}
  let f : Spins × Spins → ℝ := A.indicator 1
  have hc : Continuous f := (mismatch_clopen U).continuous_indicator continuous_const
  let μ := (vol true β l).toMeasure
  let ζ (σ : BoxConfig l) :=
    fillRegion (box l) (fun _ => spinEquiv true) (patternEquiv (box l) σ)
  let W := boltzmann (bonds l) (term l) (fun _ => β)
  let Z := numerator (bonds l) (term l) (fun _ => β) 0
  have hsum (g : Spins → ℝ) (hg : Continuous g) :
      (∫ σ, g σ ∂μ) = (∑ σ : BoxConfig l, g (ζ σ) * W σ) / Z := by
    simpa only [strength_true, readings, ContinuousMap.coe_mk] using vol_integral true l β ⟨g,hg⟩
  have hc' : Continuous (fun σ => ∫ τ, f (σ,τ) ∂μ) := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := μ) (f := fun σ τ => f (σ,τ))
        hc isCompact_univ
  have hvol : vol true β l = Ising.plusLaw β l := by
    unfold vol
    rw [show bound true = 1 from rfl, one_smul]
    rfl
  rw [← hvol, mismatch, ← integral_indicator_one (mismatch_clopen U).isClosed.measurableSet]
  change (∫ p, f p ∂μ.prod μ) = _
  rw [integral_prod f (hc.integrable_of_hasCompactSupport (.of_compactSpace _)), hsum _ hc']
  change _ / Z = _ / Z^2
  rw [sq, ← div_div]
  apply congrArg (· / Z)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [hsum (fun τ => f (ζ σ,τ)) (hc.comp (continuous_const.prodMk continuous_id)), div_mul_eq_mul_div,
    Finset.sum_mul]
  apply congrArg (· / Z)
  refine Finset.sum_congr rfl fun τ _ => ?_
  have he : (∑ x ∈ U, (ζ σ x).val 0 * (ζ τ x).val 0) =
      ∑ x ∈ U, monomial (atom l x) (multiplySpins σ τ) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    unfold ζ
    rw [fill_atom (hu hx), fill_atom (hu hx), monomial_multiply]
  simp only [f, A, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply, he]
  exact mul_right_comm _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
