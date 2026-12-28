module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Derivative

/-!
# Passing to the logarithm on the report ball

Jensen's estimate and the uniform bound on the first two moments of
each sensor control the denominator at a fixed report.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S T : I → Ω → ℝ} {c B R δ : ℝ} {n : ℕ}

private theorem upper_log {a b K : ℝ} (ha : 0 < a) (hb : Real.exp (-K) ≤ b) :
    Real.log a - Real.log b ≤ Real.exp K * |a - b| := by
  have hp := (Real.exp_pos _).trans_le hb
  rw [← Real.log_div ha.ne' hp.ne']
  calc
    _ ≤ a / b - 1 := Real.log_le_sub_one_of_pos (div_pos ha hp)
    _ = (a - b) / b := by rw [sub_div, div_self hp.ne']
    _ ≤ |a - b| / Real.exp (-K) :=
      div_le_div₀ (abs_nonneg _) (le_abs_self _) (Real.exp_pos _) hb
    _ = _ := by rw [Real.exp_neg, div_inv_eq_mul, mul_comm]

theorem log_bound {a b K : ℝ} (ha : Real.exp (-K) ≤ a) (hb : Real.exp (-K) ≤ b) :
    |Real.log a - Real.log b| ≤ Real.exp K * |a - b| := by
  rw [abs_sub_le_iff]
  refine ⟨upper_log ((Real.exp_pos _).trans_le ha) hb, ?_⟩
  rw [abs_sub_comm]
  exact upper_log ((Real.exp_pos _).trans_le hb) ha

theorem evidence_min (hs : ∀ i, Posterior.Controlled ν c B (S i)) (y : I → ℝ) :
    Real.exp (-((∑ i, (y i) ^ 2) + Fintype.card I * B)) ≤ evidence ν S y :=
  Posterior.evidence_lower (fun i => (hs i).measurable)
    (fun i => (hs i).integrable_sq) (fun i => (hs i).sq) y

theorem Moments.log_bound (h : Moments ν S T n δ) (hd : 0 ≤ δ) (hc : 0 < c)
    (hB : 0 ≤ B) (hs : ∀ i, Posterior.Controlled ν c B (S i))
    (ht : ∀ i, Posterior.Controlled ν c B (T i)) (hR : 0 ≤ R) (y : I → ℝ) :
    |Real.log (evidence ν S y) - Real.log (evidence ν T y)| ≤
      Real.exp ((∑ i, (y i)^2) + Fintype.card I * B) * error (Fintype.card I) n c B R δ :=
  (Report.log_bound (evidence_min hs y) (evidence_min ht y)).trans
    (mul_le_mul_of_nonneg_left (h.evidence_bound hd hc hB hs ht hR y) (Real.exp_pos _).le)

theorem normalize {J : Type} [Fintype J] {U : J × Fin 2 → Ω → ℝ}
    (h : ∀ i, Posterior.Controlled ν c B (U i)) (y : J × Fin 2 → ℝ) :
    Real.log (Posterior.marginal ν U y) =
      Real.log (((2 * Real.pi) ^ Fintype.card J)⁻¹) + Real.log (evidence ν U y) := by
  change Real.log (_ * evidence ν U y) = _
  exact Real.log_mul (by positivity) ((Real.exp_pos _).trans_le (evidence_min h y)).ne'

theorem Moments.log_marginal {J : Type} [Fintype J] {U V : J × Fin 2 → Ω → ℝ}
    (h : Moments ν U V n δ) (hd : 0 ≤ δ) (hc : 0 < c)
    (hB : 0 ≤ B) (hs : ∀ i, Posterior.Controlled ν c B (U i))
    (ht : ∀ i, Posterior.Controlled ν c B (V i)) (hR : 0 ≤ R) (y : J × Fin 2 → ℝ) :
    |Real.log (Posterior.marginal ν U y) - Real.log (Posterior.marginal ν V y)| ≤
      Real.exp ((∑ i, (y i)^2) + Fintype.card (J × Fin 2) * B) *
        error (Fintype.card (J × Fin 2)) n c B R δ := by
  rw [normalize hs, normalize ht, add_sub_add_left_eq_sub]
  exact h.log_bound hd hc hB hs ht hR y

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
