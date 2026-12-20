module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Concavity
public import Mathlib.Probability.Moments.Tilted

/-! The variance comparison for the tilted field in sphere.md, lines 27–32,
gives concavity of the log partition ratio in the squared field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open MeasureTheory ProbabilityTheory

theorem concaveOn_cgf_sqrt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {B : ℝ} (hB : ∀ ω, |X ω| ≤ B)
    (hv : ∀ x : ℝ, 0 < x →
      let ρ := μ.tilted (fun ω => x * X ω)
      variance (fun ω => x * X ω) ρ ≤ ∫ ω, x * X ω ∂ρ) :
    ConcaveOn ℝ (Set.Ioi 0) (fun t => cgf X μ (Real.sqrt t)) := by
  have hi (x : ℝ) : x ∈ interior (integrableExpSet X μ) := by
    have h : integrableExpSet X μ = Set.univ := by
      refine Set.eq_univ_of_forall fun t => ?_
      exact integrable_exp_mul_of_mem_Icc (t := t) hX.aemeasurable
        (ae_of_all μ fun ω => abs_le.mp (hB ω))
    rw [h, interior_univ]
    exact Set.mem_univ _
  refine concaveOn_sqrt_of_deriv (fun x _ => (analyticAt_cgf (hi x)).differentiableAt)
    (fun x _ => (analyticAt_cgf (hi x)).deriv.differentiableAt) ?_
  intro x hx
  have h := hv x hx
  dsimp only at h
  rw [variance_const_mul, variance_tilted_mul (hi x), integral_const_mul,
    integral_tilted_mul_self (hi x), iteratedDeriv_succ, iteratedDeriv_one, sq, mul_assoc] at h
  exact le_of_mul_le_mul_left h hx

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
