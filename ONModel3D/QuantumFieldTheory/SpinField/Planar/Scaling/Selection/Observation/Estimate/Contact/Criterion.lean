module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Away

/-! An equivalent speed criterion in which every reference reading uses
only pairs separated by more than the smoothing width in lattice cells. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact

open Critical NonGaussian MeasureTheory Filter
open Speed (spacing error)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {H : ℝ → ℝ} {β ξ τ δ B : ℝ}

private theorem compare {f g : ℝ → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ᶠ t in atTop, |f t - g t| ≤ D * (H t + error β t)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, |f t| ≤ C * (H t + error β t)) ↔
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop, |g t| ≤ C * (H t + error β t)) := by
  constructor
  · rintro ⟨C, hC, hc⟩
    refine ⟨C + D, add_nonneg hC hD, ?_⟩
    filter_upwards [h, hc] with t ht hc'
    rw [add_mul]
    exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans
      ((abs_sub_comm _ _).trans_le ht))).trans (add_le_add hc' le_rfl)
  · rintro ⟨C, hC, hc⟩
    refine ⟨C + D, add_nonneg hC hD, ?_⟩
    filter_upwards [h, hc] with t ht hc'
    rw [add_mul]
    exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans ht)).trans
      (add_le_add hc' le_rfl)

theorem bound_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (i : Separate.Test) (hH : ∀ᶠ t in atTop, 0 ≤ H t)
    (hβ : β < ξ) (hξ : 0 < ξ) (hξ₁ : ξ < 1) (hτ : 0 < τ) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hr : ∀ᶠ t in atTop, Charge.Regular (boxSum ν) δ B (meshRadius (spacing t))) :
    Speed.Bound H β (fun t => Separate.read i (law ν S (probeUnit ν S p) (spacing t))) ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop,
      |restricted ν (spacing t) p (width ξ τ t) i| ≤ C * (H t + error β t) := by
  obtain ⟨L, K, D, -, -, hD, hd⟩ := comparison hν hS hp i hξ hξ₁ hτ hδ hB hr
  rw [Estimate.bound_iff hν hS hp i hH (hβ.trans hξ₁).le]
  apply compare hD
  filter_upwards [hd, hH, Speed.error_rpow_le hβ (mul_pos hτ hδ)] with t ht ht' he
  exact ht.2.2.trans (mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_left ht')) hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact
