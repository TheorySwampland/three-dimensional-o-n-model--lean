module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Slow

/-!
# Identifying a fixed coefficient from the antipodal reading

The prediction is nonnegative. Dividing the remaining error by the positive
slow factor therefore determines every candidate by an ordinary limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- The free first absolute moment is nonnegative even without a bound on the observable. -/
theorem prediction_nonneg (X : Observable) (n : ℕ) : 0 ≤ prediction X n := by
  apply div_nonneg
  · exact integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  · exact integral_nonneg fun _ => (Real.exp_pos _).le

/-- The common power saving for one fixed observable, with its own constant. -/
def PowerSaving (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (V : Observable) (w : ℕ → ℝ) (η : ℝ) (X : Observable) (t : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (n : ℝ) ^ 3 * prediction (X - t • V) n +
      |antipodal ν Δ c X n - t * w n| ≤ C * (n : ℝ) ^ (-η)

/-- The coefficient is read relative to the fixed reference at the same scale. -/
def leading (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ : ℝ) (c : Part)
    (w : ℕ → ℝ) (X : Observable) : ℝ :=
  limUnder atTop fun n => antipodal ν Δ c X n / w n

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ : ℝ} {c : Part}
  {V X : Observable} {w : ℕ → ℝ} {η t : ℝ}

theorem PowerSaving.tendsto (h : PowerSaving ν Δ c V w η X t)
    (hp : ∀ n, 0 < w n) (hs : Slow w) (hη : 0 < η) :
    Tendsto (fun n => antipodal ν Δ c X n / w n) atTop (𝓝 t) := by
  obtain ⟨C, _, hC⟩ := h
  have hlim : Tendsto (fun n : ℕ => C * ((n : ℝ) ^ (-η) / w n)) atTop (𝓝 0) := by
    simpa using (hs.tendsto_rpow_neg_div hp hη).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hC] with n hn
  have hpred := mul_nonneg (show 0 ≤ (n : ℝ) ^ 3 by positivity)
    (prediction_nonneg (X - t • V) n)
  have he : antipodal ν Δ c X n / w n - t = (antipodal ν Δ c X n - t * w n) / w n := by
    rw [sub_div, mul_div_cancel_right₀ _ (hp n).ne']
  rw [Real.norm_eq_abs, he, abs_div, abs_of_pos (hp n), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((le_add_of_nonneg_left hpred).trans hn) (hp n).le

theorem PowerSaving.eq_leading (h : PowerSaving ν Δ c V w η X t)
    (hp : ∀ n, 0 < w n) (hs : Slow w) (hη : 0 < η) :
    t = leading ν Δ c w X :=
  (h.tendsto hp hs hη).limUnder_eq.symm

/-- The coefficient is unique even when the exponents and reference observables differ. -/
theorem PowerSaving.unique {V' : Observable} {η' t' : ℝ}
    (h : PowerSaving ν Δ c V w η X t) (h' : PowerSaving ν Δ c V' w η' X t')
    (hp : ∀ n, 0 < w n) (hs : Slow w) (hη : 0 < η) (hη' : 0 < η') : t = t' :=
  (h.eq_leading hp hs hη).trans (h'.eq_leading hp hs hη').symm

theorem leading_reference (hp : ∀ n, 0 < w n)
    (hm : ∀ᶠ n in atTop, w n = antipodal ν Δ c V n) :
    leading ν Δ c w V = 1 := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm] with n hn
  rw [← hn, div_self (hp n).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
