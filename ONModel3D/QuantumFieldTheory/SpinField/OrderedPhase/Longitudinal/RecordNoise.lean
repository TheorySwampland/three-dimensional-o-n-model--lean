module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockSample
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.FinitePosterior
import Mathlib.Tactic.Positivity

/-! Signed weights on the dyadic observation cell in longitudinal-zero/proof.md,
lines 84–98. First condition on the spins, then integrate the uniform
record noise estimate against the original law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory

variable {N : ℕ+} {P V : Spin N → ℝ} {t c : ℝ} {n : ℕ}

def cellWeight (P : Spin N → ℝ) (t : ℝ) (n : ℕ) (σ : SpinConfiguration N)
    (ω : Cell n → Record) : ℝ :=
  recordWeight (t^2 / ((2 : ℝ)^n)^2) (fun i => P (σ (site n i))) ω

def cellEstimate (V : Spin N → ℝ) (t c : ℝ) (n : ℕ) (ω : Cell n → Record)
    (σ : SpinConfiguration N) : ℝ :=
  ((2 : ℝ)^n)^(-(5 : ℝ)/2) *
    ∑ i, signedWeight (t^2 / ((2 : ℝ)^n)^2) c (ω i) * V (σ (site n i))

theorem continuous_cellWeight (hP : Continuous P) (t : ℝ) (n : ℕ) (ω : Cell n → Record) :
    Continuous (fun σ => cellWeight P t n σ ω) := by
  refine continuous_finsetProd _ fun i _ => ?_
  have h : Continuous (fun σ : SpinConfiguration N => P (σ (site n i))) :=
    hP.comp (continuous_apply (site n i))
  rcases ω i with _ | (_ | _)
  · exact continuous_const
  · exact continuous_const.mul (continuous_const.sub h)
  · exact continuous_const.mul h

theorem continuous_cellEstimate (hV : Continuous V) (t c : ℝ) (n : ℕ) (ω : Cell n → Record) :
    Continuous (cellEstimate V t c n ω) :=
  continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_const.mul (hV.comp (continuous_apply (site n i))))

theorem cellWeight_nonneg (ht : 0 < t) (hR : t ≤ (2 : ℝ)^n) (hp : ∀ s, P s ∈ Set.Icc 0 1)
    (σ : SpinConfiguration N) (ω : Cell n → Record) : 0 ≤ cellWeight P t n σ ω := by
  have h : t^2 / ((2 : ℝ)^n)^2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (pow_le_pow_left₀ ht.le hR 2)⟩
  exact recordWeight_nonneg h (fun i => hp (σ (site n i))) ω

theorem sum_cellWeight (P : Spin N → ℝ) (t : ℝ) (n : ℕ) (σ : SpinConfiguration N) :
    ∑ ω, cellWeight P t n σ ω = 1 :=
  sum_recordWeight _ _

variable (ν : ProbabilityMeasure (SpinConfiguration N))

theorem cell_noise_sq_le_of_spin (hv : ∀ s, |V s| ≤ 1) (hp : ∀ s, P s ∈ Set.Icc 0 1)
    (ht : 0 < t) (hR : t ≤ (2 : ℝ)^n)
    (hz : (∫ σ, V (σ 0) * (P (σ 0) - c) ∂ν.toMeasure) = 0) (σ : SpinConfiguration N) :
    (∑ ω, cellWeight P t n σ ω * (cellEstimate V t c n ω σ -
      fullSample ν (fun s => V s * (P s - c)) n σ)^2) ≤ 1/t^2 := by
  have hc : (Fintype.card (Cell n) : ℝ) ≤ ((2 : ℝ)^n)^3 := by
    rw [card_cell, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have he := scaled_sub_sq_le ht hR hc c (P := fun i => P (σ (site n i)))
    (v := fun i => V (σ (site n i))) (fun _ => hp _) (fun _ => hv _)
  simp only [cellWeight, cellEstimate, fullSample, weightedSample, hz, sub_zero, one_mul]
  simpa only [mul_comm (V _) (P _ - c)] using he

theorem cell_noise_sq_le (hP : Continuous P) (hV : Continuous V)
    (hv : ∀ s, |V s| ≤ 1) (hp : ∀ s, P s ∈ Set.Icc 0 1)
    (ht : 0 < t) (hR : t ≤ (2 : ℝ)^n)
    (hz : (∫ σ, V (σ 0) * (P (σ 0) - c) ∂ν.toMeasure) = 0) :
    (∑ ω, ∫ σ, cellWeight P t n σ ω * (cellEstimate V t c n ω σ -
      fullSample ν (fun s => V s * (P s - c)) n σ)^2 ∂ν.toMeasure) ≤ 1/t^2 := by
  have hf := continuous_fullSample ν (hV.mul (hP.sub (continuous_const (y := c)))) n
  have hi (ω : Cell n → Record) (_ : ω ∈ Finset.univ) : Integrable (fun σ =>
      cellWeight P t n σ ω * (cellEstimate V t c n ω σ -
        fullSample ν (fun s => V s * (P s - c)) n σ)^2) ν.toMeasure :=
    ((continuous_cellWeight hP t n ω).mul
      (((continuous_cellEstimate hV t c n ω).sub hf).pow 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  rw [← integral_finsetSum _ hi]
  exact (integral_mono (integrable_finsetSum _ hi) (integrable_const _)
    (cell_noise_sq_le_of_spin ν hv hp ht hR hz)).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
