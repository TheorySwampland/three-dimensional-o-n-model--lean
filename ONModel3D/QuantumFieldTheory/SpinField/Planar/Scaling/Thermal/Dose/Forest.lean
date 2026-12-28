module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Kernel

/-! From the pointwise critical forest inequality to the two analytic
bounds for the actual table. No convergence assumption on the subtracted
vacuum series is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open Filter MeasureTheory PowerSeries

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : ℕ → ℝ}
  {M R K : ℕ} {a C : ℝ} {v : Vacuum}

theorem bounds (hR : 0 < R) (hK : 0 < K) (hC : 0 < C) (ha : 0 < a)
    (he : exponent a K < 3) (hv : ∀ x, v 0 x = 1)
    (h : ∀ n flag, Dominated M R K a C (kernel ν T M R v n flag)) :
    Bounds ν T M R (constant (C * (2 * cost M (exponent a K)))) (gain a K)
      (series M R v) := by
  have hb (n : ℕ) (flag : Bool) := (h n flag).coefficient hR hK hC ha he
    (by simp : Fintype.card (Fin n ⊕ Fin 2) = n+2)
  simp_rw [← coeff_kernel hR] at hb
  exact ⟨constant_series M R hv, fun n => hb n false, fun n => hb n true⟩

theorem of_dominated (hK : 0 < K) (hC : 0 < C) (ha : 0 < a)
    (he : exponent a K < 3)
    (h : ∀ᶠ R in atTop, ∃ v : Vacuum, (∀ x, v 0 x = 1) ∧
      ∀ n flag, Dominated M R K a C (kernel ν T M R v n flag)) :
    Forest ν T M := by
  have hE := cost_pos M (exponent_pos ha K) he
  refine ⟨_,constant_pos (show 0 ≤ C * (2 * cost M (exponent a K)) by positivity),
    _,gain_pos ((exponent_le ha.le K).trans_lt he) hK,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with R hR hR'
  obtain ⟨v,hv,h⟩ := hR
  exact ⟨_,bounds hR' hK hC ha he hv h⟩

/-- The upper thermal dimension 11/4 permits a single fixed cutoff for
all cluster exponents. The gain in this choice is 1/144. -/
theorem fixed (hC : 0 < C)
    (h : ∀ᶠ R in atTop, ∃ v : Vacuum, (∀ x, v 0 x = 1) ∧
      ∀ n flag, Dominated M R 12 (11/4) C (kernel ν T M R v n flag)) :
    ∃ B > (0 : ℝ), ∀ᶠ R in atTop, ∃ A, Bounds ν T M R B (1/144) A := by
  have he : exponent (11/4) 12 < 3 := by norm_num [exponent]
  have hE := cost_pos M (exponent_pos (by norm_num : (0:ℝ) < 11/4) 12) he
  refine ⟨_,constant_pos (show 0 ≤ C * (2 * cost M (exponent (11/4) 12)) by positivity),?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with R hR hR'
  obtain ⟨v,hv,h⟩ := hR
  rw [show (1:ℝ)/144 = gain (11/4) 12 by norm_num [gain]]
  exact ⟨_,bounds hR' (by decide) hC (by norm_num) he hv h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end
