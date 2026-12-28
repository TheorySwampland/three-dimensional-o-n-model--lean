module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Evidence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Derivative of a weighted observation integral and of a normalized posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter

variable {Ω I : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype I]

open StatisticalMechanics.PhaseDiagram.Infrared (hasDerivAt_integral_compact)

namespace Motion

variable (P : Motion I Ω) (ν : ProbabilityMeasure Ω)
    {S : I × Fin 2 → Ω → ℝ} {X : Ω → ℝ}

/-- A fixed additional observable need only be continuous in the spins. -/
theorem weighted_derivative (hS : ∀ k, Continuous (S k)) (y : I × Fin 2 → ℝ)
    (hX : Continuous X) (i : I) (b : Axis) :
    HasDerivAt (fun t => ∫ ω, X ω * likelihood (P.move S i b t) y ω ∂ν.toMeasure)
      (∫ ω, (X * score S P.velocity y i b) ω * likelihood S y ω ∂ν.toMeasure) 0 := by
  let A (t : ℝ) (ω : Ω) := X ω * likelihood (P.move S i b t) y ω
  let B (t : ℝ) (ω : Ω) := X ω * (P.slope S y i b t ω * likelihood (P.move S i b t) y ω)
  have hl := P.continuous_likelihood hS y i b
  have ha (t : ℝ) : Continuous (A t) := by
    have hfix : Continuous fun ω : Ω => (t, ω) := continuous_const.prodMk continuous_id
    have hpair := hX.fun_mul (hl.comp hfix)
    simpa only [A, Function.comp_apply] using hpair
  have hb : Continuous (Function.uncurry B) := by
    have hxs : Continuous (fun p : ℝ × Ω => X p.2) := hX.comp continuous_snd
    have hpair := hxs.fun_mul ((P.continuous_slope hS y i b).fun_mul hl)
    change Continuous (fun p : ℝ × Ω => B p.1 p.2)
    exact hpair
  have hd (t : ℝ) (ω : Ω) : HasDerivAt (fun r => A r ω) (B t ω) t := by
    have hpair := (P.likelihood_derivative S y i b t ω).const_mul (X ω)
    exact hpair
  have hi := hasDerivAt_integral_compact (μ := ν.toMeasure) A B ha hb hd 0
  simpa only [A, B, slope_zero, move_zero, Pi.mul_apply, mul_assoc] using hi

theorem evidence_derivative (hS : ∀ k, Continuous (S k)) (y : I × Fin 2 → ℝ)
    (i : I) (b : Axis) :
    HasDerivAt (fun t => ∫ ω, likelihood (P.move S i b t) y ω ∂ν.toMeasure)
      (∫ ω, score S P.velocity y i b ω * likelihood S y ω ∂ν.toMeasure) 0 := by
  simpa only [Pi.mul_apply, one_mul] using P.weighted_derivative ν hS y
    (show Continuous (fun _ : Ω => (1 : ℝ)) from continuous_const) i b

theorem posterior_derivative (hS : ∀ k, Continuous (S k)) (y : I × Fin 2 → ℝ)
    (hX : Continuous X) (i : I) (b : Axis) :
    HasDerivAt (fun t => posterior ν (P.move S i b t) y X)
      (posterior ν S y (X * score S P.velocity y i b) -
        posterior ν S y X * posterior ν S y (score S P.velocity y i b)) 0 := by
  have hz := (evidence_pos ν (fun k => (hS k).measurable) y).ne'
  have h := (P.weighted_derivative ν hS y hX i b).div (P.evidence_derivative ν hS y i b)
    (by rw [move_zero]; exact hz)
  simp only [move_zero] at h
  unfold posterior
  convert h using 1
  field_simp

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
