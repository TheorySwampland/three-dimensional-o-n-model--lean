module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.HighResponse
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.GreenOperator
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ResidualGreen
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.GreenVariational
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Vector

/-! The actual signal in longitudinal-zero/sparse.md, lines 34–60. For every
stationary ergodic Gibbs law and polynomial, dyadic residual costs decay by
block energy. No continuum asymptotic of the Green kernel is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Longitudinal.Sparse

open StatisticalMechanics.PhaseDiagram
open PolynomialField

variable {N : ℕ+} {β D a : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {F : Spin N → ℝ}

theorem polynomial_oneReading (hF : IsPolynomial F) (i : Fin 1) :
    IsPolynomial (fun s => oneReading F s i) := by
  refine hF.congr fun s => ?_
  rw [Fin.eq_zero i]
  rfl

theorem exists_highSignal_of_bound (ht : IsTranslationInvariant ν) (hF : Continuous F)
    (ha : a = ∫ σ, F (σ 0) ∂ν.toMeasure) (hD : 0 ≤ D)
    (hb : CenteredBound D ν (oneReading F)) :
    ∃ K : CellOperator, HighSignal ν (fun n => cellSignal n F a) K := by
  choose K hk hp he using fun n => exists_green_operator_scaled (cellSource n)
    (show 0 ≤ D / ((2:ℝ)^n)^2 by positivity)
  refine ⟨K,fun n => continuous_cellSignal n hF a,hk,hp,?_,?_⟩
  · intro n v
    rw [he]
    exact cellSignal_mgf ht hF ha hb n v
  · exact tendsto_cost_cellProjection hk hp (fun n => residual_green_le hD (he n))

theorem exists_highSignal (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (hF : IsPolynomial F)
    (ha : a = ∫ σ, F (σ 0) ∂ν.toMeasure) :
    ∃ K : CellOperator, HighSignal ν (fun n => cellSignal n F a) K := by
  obtain ⟨D,hD,hb⟩ := exists_centered_bound (Q := oneReading F) hβ (polynomial_oneReading hF)
  exact exists_highSignal_of_bound he.2.1 hF.continuous ha hD (hb ν he)

end Longitudinal.Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
