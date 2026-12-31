module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Condition on the event that the local sum exceeds its budget. If
the event is cheap its excess integral vanishes. Otherwise the clipping
levels give a deterministic bound on the integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local

open PhaseDiagram Stiffness Stem

open MeasureTheory
open Color (amplitude)

variable {N : ℕ+} {β K M B w : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p : SpinSpace N} {d : ℕ} {k : Fin 3}

theorem excess_integral_le {F : SpinConfiguration N → ℝ} (hF : Continuous F) (hB : 0 ≤ B)
    (hM : 0 ≤ M) (hFM : ∀ σ, F σ ≤ M)
    (h : ∀ P : ProbabilityMeasure (SpinConfiguration N), IsCheap ν K P →
      (∫ σ, F σ ∂P.toMeasure) ≤ B) :
    (∫ σ, max (F σ - B) 0 ∂ν.toMeasure) ≤ Real.exp (-K) * M := by
  let A := {σ | B < F σ}
  have hA : MeasurableSet A := measurableSet_lt measurable_const hF.measurable
  have he : (fun σ => max (F σ - B) 0) = A.indicator (fun σ => F σ - B) := by
    funext σ
    by_cases hσ : B < F σ
    · rw [Set.indicator_of_mem (show σ ∈ A from hσ), max_eq_left (sub_nonneg.mpr hσ.le)]
    · rw [Set.indicator_of_notMem (show σ ∉ A from hσ), max_eq_right (sub_nonpos.mpr (not_lt.mp hσ))]
  rw [he,integral_indicator hA]
  rcases le_total (ν.toMeasure.real A) (Real.exp (-K)) with hsmall | hlarge
  · have hi : Integrable (fun σ => F σ - B) ν.toMeasure :=
      (hF.sub continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine (setIntegral_mono_on hi.integrableOn (integrable_const M) hA
      (fun σ _ => (sub_le_self _ hB).trans (hFM σ))).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hsmall hM
  · have hpos := (Real.exp_pos _).trans_le hlarge
    have hP := isCheap_under hpos hlarge
    have hi : Integrable F (under ν A hpos).toMeasure :=
      hF.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_under hpos, integral_sub hi (integrable_const _), integral_const,
      probReal_univ, one_smul]
    exact (mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr (h _ hP))).trans
      (mul_nonneg (Real.exp_pos _).le hM)

theorem bill_le (β t : ℝ) (n d : ℕ) (k : Fin 3) (a : Site → ℝ) :
    bill β t n d k a ≤ (box (3*n)).card * (3*t) := by
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold price
  change clip t _ + clip t _ + clip t _ ≤ _
  exact (add_le_add (add_le_add (clip_le_t _ _) (clip_le_t _ _)) (clip_le_t _ _)).trans
    (by linarith only)

theorem Controlled.tail (hc : Controlled β ν p d k w) (hw : 0 ≤ w) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ t : ℝ, 0 ≤ t →
      (∫ σ, max (bill β t n d k (amplitude p σ) - w * (box (3*n)).card) 0 ∂ν.toMeasure) ≤
        Real.exp (-(κ * (box (3*n)).card)) * ((box (3*n)).card * (3*t)) := by
  obtain ⟨κ,hκ,n₀,h₀⟩ := hc
  refine ⟨κ,hκ,n₀,fun n hn t ht => ?_⟩
  exact excess_integral_le ((continuous_bill β t n d k).comp (Color.continuous_amplitude p))
    (by positivity) (by positivity) (fun _ => bill_le _ _ _ _ _ _) (h₀ n hn t)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local
end
