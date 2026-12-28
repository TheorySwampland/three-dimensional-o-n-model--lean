module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Iteration

/-!
# The limiting subtraction

A finite-interval drift bound suffices for the Cauchy criterion at all integer
radii. Passing the upper endpoint to infinity also gives a uniform estimate
starting at any admissible radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Calibration

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ : ℝ} {c : Part}
    {ε C H θ e M L : ℝ} {V X : Observable} {r t n k : ℕ}

namespace Trial

local notation "w" => antipodal ν Δ c V
local notation "l" => antipodal ν Δ c X
local notation "b" => trialRatio ν Δ c V X
local notation "D" => residual ν Δ c V X

local notation "λ₀" => leading ν Δ c (antipodal ν Δ c V) X

/-- The ratio converges even if neither of the two readings has a limit. -/
theorem tendsto (h : Trial ν Δ c ε C H θ e V X r t)
    (hf : FiniteComparison ν Δ c ε C) : Tendsto b atTop (𝓝 λ₀) := by
  let η := ε / 2
  have hη : 0 < η := half_pos h.tol.exponent
  obtain ⟨M, hM⟩ := PredictionBound.exists_bound ε r t (D t)
  have heq := positiveFactor_eventuallyEq h.ref.eventually_pos
  have h₀ : Tendsto (fun n : ℕ => (n : ℝ) ^ (-η) / w n) atTop (𝓝 0) := by
    refine (((h.ref.slow h.tol.height hf).congr heq.symm).tendsto_rpow_neg_div
      (positiveFactor_pos _) hη).congr' ?_
    filter_upwards [heq] with n hn
    exact congrArg (_ / ·) hn
  have hlim : Tendsto (fun n : ℕ =>
      e / θ * (2 * 2 ^ η * ((t : ℝ) / n) ^ η * M) / w n) atTop (𝓝 0) := by
    have ht := h₀.const_mul (e / θ * (2 * 2 ^ η * (t : ℝ) ^ η * M))
    rw [mul_zero] at ht
    refine ht.congr' (.of_forall fun n => ?_)
    dsimp only
    rw [Real.rpow_neg (by positivity), Real.div_rpow (by positivity) (by positivity)]
    ring
  have hc : CauchySeq b := by
    apply Metric.cauchySeq_iff'.2
    intro d hd
    obtain ⟨n, hn, h₁⟩ :=
      ((eventually_ge_atTop t).and (hlim.eventually (gt_mem_nhds hd))).exists
    refine ⟨n, fun k hk => ?_⟩
    rw [Real.dist_eq]
    exact ((le_div_iff₀ (h.ref.positive n hn)).2
      (h.drift hn (h.decay hM hn) k hk)).trans_lt h₁
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

/-- Quantitative tail bound with the same first radius as the input estimate. -/
theorem tail (h : Trial ν Δ c ε C H θ e V X r t)
    (hf : FiniteComparison ν Δ c ε C) (hn : t ≤ n)
    (hM : PredictionBound ε r n (D n) M) :
    |λ₀ - b n| * w n ≤ e / θ * M := by
  apply le_of_tendsto (((h.tendsto hf).sub_const (b n)).abs.mul_const (w n))
  filter_upwards [eventually_ge_atTop n] with m hm
  exact h.drift hn hM m hm

/-- Cost in the measured antipodal coefficient. -/
theorem measured (h : Trial ν Δ c ε C H θ e V X r t)
    (hf : FiniteComparison ν Δ c ε C) (hn : t ≤ n)
    (hM : PredictionBound ε r n (D n) M) :
    |λ₀ * w n - l n| ≤ e / θ * M := by
  rw [← h.trial_mul hn, ← sub_mul, abs_mul, abs_of_pos (h.ref.positive n hn)]
  exact h.tail hf hn hM

/-- The limiting coefficient also controls the original prediction envelope. -/
theorem limiting (h : Trial ν Δ c ε C H θ e V X r t)
    (hf : FiniteComparison ν Δ c ε C) (hn : t ≤ n)
    (hM : PredictionBound ε r n (D n) M) :
    PredictionBound ε r n (X - λ₀ • V) (2 * M) := by
  refine (h.retune hn hM λ₀).mono ?_
  have hb := mul_le_mul_of_nonneg_left (h.tail hf hn hM)
    (show 0 ≤ 2 * H by linarith [h.tol.height])
  have hc := mul_le_mul_of_nonneg_right h.tol.ratio_height hM.nonneg
  linarith

/-- The two errors in the frozen subtraction estimate share one exponent. -/
theorem powerSaving (h : Trial ν Δ c ε C H θ e V X r t)
    (hf : FiniteComparison ν Δ c ε C) :
    PowerSaving ν Δ c V w (ε / 2) X λ₀ := by
  obtain ⟨M, hM⟩ := PredictionBound.exists_bound ε r t (D t)
  let η := ε / 2
  let A := 3 * (2 * 2 ^ η * (t : ℝ) ^ η * M)
  have hA : 0 ≤ A := by
    have := hM.nonneg
    unfold A
    positivity
  refine ⟨A + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop t] with n hn
  let N := 2 * 2 ^ η * ((t : ℝ) / n) ^ η * M
  have hN : PredictionBound ε r n (D n) N := h.decay hM hn
  have h₁ := (h.limiting hf hn hN).last (h.ref.start.trans hn) (h.first_pos.trans_le hn)
  have h₂ := (h.measured hf hn hN).trans (mul_le_of_le_one_left hN.nonneg h.tol.ratio_le_one)
  rw [abs_sub_comm] at h₂
  calc
    _ ≤ 2 * N + N := add_le_add h₁ h₂
    _ = A * (n : ℝ) ^ (-η) := by
      unfold A N
      rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity)]
      ring
    _ ≤ (A + 1) * (n : ℝ) ^ (-η) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Trial
end Calibration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
