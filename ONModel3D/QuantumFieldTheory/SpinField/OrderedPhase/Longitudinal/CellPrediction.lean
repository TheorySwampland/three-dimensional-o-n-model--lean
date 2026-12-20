module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PredictionVariance
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordCovariance
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordNoise

/-! The finite-scale comparison in longitudinal-zero/proof.md, lines 84–111.
The two signed record estimates each cost at most the reciprocal observation
strength in L². The second moment of the comparison reading remains explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P V Z Q : Spin N → ℝ} {t c : ℝ} {n : ℕ}

def weightedProduct (P V : Spin N → ℝ) (c : ℝ) (s : Spin N) : ℝ := V s * (P s - c)

theorem continuous_weightedProduct (hP : Continuous P) (hV : Continuous V) (c : ℝ) :
    Continuous (weightedProduct P V c) :=
  hV.mul (hP.sub continuous_const)

def CellComparison (ν : ProbabilityMeasure (SpinConfiguration N)) (P V Z : Spin N → ℝ)
    (t c : ℝ) (n : ℕ) : Prop :=
  ∃ a : (Cell n → Record) → ℝ, ∀ ω,
    (∫ σ, cellWeight P t n σ ω * (cellEstimate V t c n ω σ - a ω)^2 ∂ν.toMeasure) ≤
      ∫ σ, cellWeight P t n σ ω * (cellEstimate Z t c n ω σ)^2 ∂ν.toMeasure

theorem CellComparison.sqrt_predictionError_le (h : CellComparison ν P V Z t c n)
    (hP : Continuous P) (hV : Continuous V) (hZ : Continuous Z)
    (hp : ∀ s, P s ∈ Set.Icc 0 1) (hv : ∀ s, |V s| ≤ 1) (hz : ∀ s, |Z s| ≤ 1)
    (hA : (∫ σ, weightedProduct P V c (σ 0) ∂ν.toMeasure) = 0)
    (hB : (∫ σ, weightedProduct P Z c (σ 0) ∂ν.toMeasure) = 0)
    (ht : 0 < t) (hR : t ≤ (2 : ℝ)^n) :
    √(predictionError ν.toMeasure (cellWeight P t n) (fullSample ν (weightedProduct P V c) n)
        (estimate ν.toMeasure (cellWeight P t n) (fullSample ν (weightedProduct P V c) n))) ≤
      2 * (1/t) + √(∫ σ, (fullSample ν (weightedProduct P Z c) n σ)^2 ∂ν.toMeasure) := by
  refine predictionError_le_of_variance ν.toMeasure (continuous_cellWeight hP t n)
    (cellWeight_nonneg ht hR hp) (sum_cellWeight P t n)
    (continuous_fullSample ν (continuous_weightedProduct hP hV c) n)
    (continuous_fullSample ν (continuous_weightedProduct hP hZ c) n)
    (continuous_cellEstimate hV t c n) (continuous_cellEstimate hZ t c n) h
    ?_ ?_ (one_div_nonneg.mpr ht.le)
  · rw [div_pow, one_pow]
    exact cell_noise_sq_le ν hP hV hv hp ht hR hA
  · rw [div_pow, one_pow]
    exact cell_noise_sq_le ν hP hZ hz hp ht hR hB

theorem CellComparison.abs_pair_le (h : CellComparison ν P V Z t c n)
    (hP : Continuous P) (hV : Continuous V) (hZ : Continuous Z) (hQ : Continuous Q)
    (hp : ∀ s, P s ∈ Set.Icc 0 1) (hv : ∀ s, |V s| ≤ 1) (hz : ∀ s, |Z s| ≤ 1)
    (hA : (∫ σ, weightedProduct P V c (σ 0) ∂ν.toMeasure) = 0)
    (hB : (∫ σ, weightedProduct P Z c (σ 0) ∂ν.toMeasure) = 0)
    (ht : 0 < t) (hR : t ≤ (2 : ℝ)^n) :
    |∫ σ, fullSample ν (weightedProduct P V c) n σ * fullSample ν Q n σ ∂ν.toMeasure| ≤
      √(∫ σ, (fullSample ν (weightedProduct P V c) n σ)^2 ∂ν.toMeasure) *
        √(∑ ω, mass ν.toMeasure (cellWeight P t n) ω *
          (estimate ν.toMeasure (cellWeight P t n) (fullSample ν Q n) ω)^2) +
      (2 * (1/t) + √(∫ σ, (fullSample ν (weightedProduct P Z c) n σ)^2 ∂ν.toMeasure)) *
        √(∫ σ, (fullSample ν Q n σ)^2 ∂ν.toMeasure) := by
  refine (abs_integral_mul_le_prediction ν.toMeasure (continuous_cellWeight hP t n)
    (cellWeight_nonneg ht hR hp) (sum_cellWeight P t n)
    (continuous_fullSample ν (continuous_weightedProduct hP hV c) n)
    (continuous_fullSample ν hQ n)).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (h.sqrt_predictionError_le hP hV hZ hp hv hz hA hB ht hR)
    (Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
end
