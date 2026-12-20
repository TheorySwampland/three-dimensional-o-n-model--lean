module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.UnitNewton
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SquareApproximation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockApproximation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FullPair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.WaveTest

/-! Second moments of unit-cube sums in longitudinal-zero/proof.md, lines
33 and 108–112. A single positive geometric constant works for all the
polynomial readings in the encoding. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Longitudinal.Sparse

open StatisticalMechanics.PhaseDiagram PolynomialField

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)} {F G : Spin N → ℝ}

theorem tendsto_full_square (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hw : HasWave (encode N) ν W) (hF : DegreeLE 4 F) :
    Tendsto (fun n => ∫ σ, (fullSample ν F n σ)^2 ∂ν.toMeasure)
      atTop (𝓝 (‖W F‖^2 * unitNewton)) := by
  obtain ⟨f,d,hf,hz,hi,hd,ha⟩ := exists_unit_approximation he hβ hF.isPolynomial
  refine tendsto_integral_sq_of_approx ν.toMeasure
    (continuous_fullSample ν hF.isPolynomial.continuous)
    (fun l n => continuous_scalarSample ν hF (dyadicScale n) (f l)) hd ha ?_
    ((tendsto_unitNewton hf hz hi).const_mul (‖W F‖^2))
  intro l
  have ht := (hw.pair hF hF (f l) (f l)).comp tendsto_dyadicScale
  rw [real_inner_self_eq_norm_sq] at ht
  simpa only [Function.comp_def,sq] using ht

theorem tendsto_full_pair (he : IsErgodicGibbsState β ν) (hβ : 0 < β)
    (hw : HasWave (encode N) ν W) (hF : DegreeLE 4 F) (hG : DegreeLE 4 G) :
    Tendsto (fun n => ∫ σ, fullSample ν F n σ * fullSample ν G n σ ∂ν.toMeasure)
      atTop (𝓝 (⟪W F,W G⟫_ℝ * unitNewton)) :=
  tendsto_full_pair_of_square (fun _ => tendsto_full_square he hβ hw) hF hG

end Longitudinal.Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
