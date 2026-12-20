module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.RecordNoise
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PredictionError
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FullPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Binary observations of the projection length in continuity/small.md,
lines 29–34. Centering removes the constant in the recording probability.
The estimator for the original reading is three times the signed count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory Longitudinal.Sparse

variable {N : ℕ+} {r : Spin N → ℝ} {t : ℝ} {n : ℕ}

def binary (r : Spin N → ℝ) (s : Spin N) : ℝ := (1 + r s) / 3

theorem continuous_binary (hc : Continuous r) : Continuous (binary r) :=
  (continuous_const.add hc).div_const _

theorem binary_bounds (hr : ∀ s, r s ∈ Set.Icc 0 1) (s : Spin N) :
    binary r s ∈ Set.Icc (1/3) (1-1/3) := by
  unfold binary
  constructor <;> linarith only [(hr s).1, (hr s).2]

theorem binary_mem (hr : ∀ s, r s ∈ Set.Icc 0 1) (s : Spin N) :
    binary r s ∈ Set.Icc 0 1 :=
  ⟨le_trans (by norm_num) (binary_bounds hr s).1, le_trans (binary_bounds hr s).2 (by norm_num)⟩

variable (ν : ProbabilityMeasure (SpinConfiguration N))

private theorem fullSample_constant (c : ℝ) (n : ℕ) (σ : SpinConfiguration N) :
    fullSample ν (fun _ => c) n σ = 0 := by
  simp [fullSample, weightedSample]

theorem fullSample_binary (hc : Continuous r) (n : ℕ) (σ : SpinConfiguration N) :
    fullSample ν (binary r) n σ = (1/3) * fullSample ν r n σ := by
  have he : binary r = (1/3 : ℝ) • ((fun _ => (1 : ℝ)) + r) := by
    funext s
    simp only [binary, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    ring
  rw [he, fullSample_smul, fullSample_add ν continuous_const hc, fullSample_constant, zero_add]

theorem binary_error_le (hc : Continuous r) (hr : ∀ s, r s ∈ Set.Icc 0 1)
    (ht : 0 < t) (hR : t ≤ (2 : ℝ)^n) :
    predictionError ν.toMeasure (cellWeight (binary r) t n) (fullSample ν r n)
      (estimate ν.toMeasure (cellWeight (binary r) t n) (fullSample ν r n)) ≤ 9/t^2 := by
  let c := ∫ σ, binary r (σ 0) ∂ν.toMeasure
  let g (ω : Cell n → Record) := ((2 : ℝ)^n)^(-(5 : ℝ)/2) *
    ∑ i, signedWeight (t^2 / ((2 : ℝ)^n)^2) c (ω i)
  have hb := continuous_binary hc
  have hi : Integrable (fun σ => binary r (σ 0)) ν.toMeasure :=
    (hb.comp (continuous_apply 0)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz : (∫ σ, (1 : ℝ) * (binary r (σ 0) - c) ∂ν.toMeasure) = 0 := by
    simp only [one_mul, integral_sub hi (integrable_const _), integral_const, probReal_univ,
      one_smul, c, sub_self]
  have hnoise := cell_noise_sq_le ν hb (V := fun _ => 1) continuous_const
    (fun _ => (abs_one : |(1 : ℝ)| = 1).le) (binary_mem hr) ht hR hz
  have hcell (ω : Cell n → Record) (σ : SpinConfiguration N) :
      cellEstimate (fun _ => 1) t c n ω σ = g ω := by simp [cellEstimate, g]
  have hs (σ : SpinConfiguration N) :
      fullSample ν (fun s => 1 * (binary r s - c)) n σ = (1/3) * fullSample ν r n σ := by
    simp only [one_mul]
    change fullSample ν (binary r - fun _ => c) n σ = _
    rw [fullSample_sub ν hb continuous_const, fullSample_constant, sub_zero, fullSample_binary ν hc]
  simp only [hcell, hs] at hnoise
  refine (predictionError_min ν.toMeasure (continuous_cellWeight hb t n)
    (cellWeight_nonneg ht hR (binary_mem hr)) (sum_cellWeight (binary r) t n)
    (continuous_fullSample ν hc n) (fun ω => 3 * g ω)).trans ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hnoise
    (by norm_num : (0 : ℝ) ≤ 9)).trans_eq (by ring))
  rw [predictionError, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  dsimp only
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
