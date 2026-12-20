module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SignBlock
public import NonzeroQFT.TorusBoundaryComparisonSpin
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Finite comparisons in the two hidden coordinates of
`continuity/resample.md`. Signed exterior fields are allowed on
the first coordinate. The ratio of weights is tested against the
associated product of the two aligned partition functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval


variable {V E : Type} [Fintype V]

theorem signed_ratio [DecidableEq V] [Fintype E] (p : E → V → ℕ)
    {A B U W : E → ℝ} (ha : ∀ e, |A e| ≤ U e)
    (hd : ∀ e, |B e - A e| ≤ W e - U e) :
    numerator Finset.univ p B 0 * numerator Finset.univ p U 0 ≤
      numerator Finset.univ p A 0 * numerator Finset.univ p W 0 := by
  have he := compare_endpoints (fun s =>
    (sign_log_deriv p U (W-U) s).sub (sign_log_deriv p A (B-A) s)) (by
      intro s hs
      have hb (e : E) : |vary A (B-A) s e| ≤ vary U (W-U) s e := by
        unfold vary
        rw [Pi.sub_apply,Pi.sub_apply]
        refine (abs_add_le _ _).trans (add_le_add (ha e) ?_)
        rw [abs_mul,abs_of_nonneg hs.1]
        exact mul_le_mul_of_nonneg_left (hd e) hs.1
      apply sub_nonneg.mpr
      refine Finset.sum_le_sum fun e _ => (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (hd e) (abs_expectation_le_of_abs_coupling_le Finset.univ p _ _
        (fun f _ => hb f) _) (abs_nonneg _) ((abs_nonneg _).trans (hd e)))
  simp only [Pi.sub_apply,vary_zero,vary_one_sub] at he
  have h (a : E → ℝ) := partition_pos Finset.univ p a
  rw [← Real.log_le_log_iff (mul_pos (h B) (h U)) (mul_pos (h A) (h W)),
    Real.log_mul (h B).ne' (h U).ne',Real.log_mul (h A).ne' (h W).ne']
  linarith only [he]

variable {P Q F : (V → I) → ℝ}

theorem positive_integral (μ : Measure I) [IsProbabilityMeasure μ]
    (hp : Continuous P) (hpos : ∀ t, 0 < P t) :
    0 < ∫ u, P u ∂Measure.pi fun _ => μ := by
  rw [integral_pos_iff_support_of_nonneg (fun t => (hpos t).le)
      (hp.integrable_of_hasCompactSupport (.of_compactSpace _)),
    show Function.support P = Set.univ from
      Set.eq_univ_of_forall fun t => (hpos t).ne',measure_univ]
  exact zero_lt_one

theorem mean_le (μ : Measure I) [IsProbabilityMeasure μ]
    (hp : BlockPartition P) (hq : Continuous Q) (hpos : ∀ t, 0 < Q t)
    (hr : ∀ u v, u ≤ v → Q v * P u ≤ Q u * P v) (hf : Continuous F) (hm : Monotone F) :
    (∫ u, F u * Q u ∂Measure.pi fun _ => μ) / (∫ u, Q u ∂Measure.pi fun _ => μ) ≤
    (∫ u, F u * P u ∂Measure.pi fun _ => μ) / (∫ u, P u ∂Measure.pi fun _ => μ) := by
  have ha : Antitone (fun u => Q u / P u) := fun u v h =>
    (div_le_div_iff₀ (hp.pos v) (hp.pos u)).mpr (hr u v h)
  have he := AmplitudeGrid.opposite μ hp.continuous hf
    (hq.div hp.continuous fun u => (hp.pos u).ne') (fun u => (hp.pos u).le)
    hp.lattice hm ha
  rw [div_le_div_iff₀ (positive_integral μ hq hpos)
    (positive_integral μ hp.continuous hp.pos),mul_comm]
  have hd (u : V → I) : (Q / P) u * P u = Q u := div_mul_cancel₀ _ (hp.pos u).ne'
  simpa only [mul_assoc,hd] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
