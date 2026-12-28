module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Uniform

/-!
# The normalization of wide fixed templates

At an arbitrarily large fixed separation ratio, first take the width to
infinity. The uniform subtraction estimate and slow variation then identify
the limit at the actual width. No rate for the measured factor is needed.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- Evaluate the relative factor at a fixed positive integer scale ratio. -/
theorem Slow.tendsto_mul_index {w : ℕ → ℝ} (hs : Slow w) {K : ℕ} (hK : 0 < K) :
    Tendsto (fun R : ℕ+ => w R.val / w (K * R.val)) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro d hd
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hlt : ((K : ℝ) + 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hs ((K : ℝ) + 1)⁻¹ 1 (by positivity) hlt d hd)
  filter_upwards [tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop N)]
    with R hR
  have hr : R.val ≤ K * R.val := Nat.le_mul_of_pos_left _ hK
  rw [Real.dist_eq]
  apply hN _ (hR.trans hr) _
  · rw [inv_mul_le_iff₀ (by positivity), Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [one_mul]
    exact_mod_cast hr

namespace Calibration

/-- A fixed multiplier may depend on the desired accuracy, but is fixed
before the width tends to infinity. -/
theorem tendsto_of_scaled {w : ℕ → ℝ} {u : ℕ+ → ℝ} (hs : Slow w)
    (hp : ∀ᶠ n in atTop, 0 < w n)
    (h : ∀ d : ℝ, 0 < d → ∃ K : ℕ, 0 < K ∧ ∀ᶠ R : ℕ+ in atTop,
      |u R * w (K * R.val) - 1| ≤ d) :
    Tendsto (fun R : ℕ+ => u R * w R.val) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d := min (ε / 4) 1
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨K, hK, hu⟩ := h d hd
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  filter_upwards [hu, (Metric.tendsto_nhds.1 (hs.tendsto_mul_index hK)) d hd,
    tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop N)] with R h₁ h₂ hR
  let a := u R * w (K * R.val)
  let b := w R.val / w (K * R.val)
  have h₀ := hN _ (hR.trans (Nat.le_mul_of_pos_left _ hK))
  have heq : u R * w R.val - 1 = (a - 1) * b + (b - 1) := by
    unfold a b
    field_simp
    ring
  have h₃ : |b - 1| < d := by simpa only [Real.dist_eq] using h₂
  have hb : |b| ≤ 2 := by
    have hle : d ≤ 1 := min_le_right _ _
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp h₃).1], by linarith [(abs_lt.mp h₃).2]⟩
  rw [Real.dist_eq, heq]
  calc
    _ ≤ |(a - 1) * b| + |b - 1| := abs_add_le _ _
    _ ≤ d * 2 + d := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul h₁ hb (abs_nonneg _) hd.le) h₃.le
    _ < ε := by linarith [show d ≤ ε / 4 from min_le_left _ _]

namespace Reference

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ}
    {z : Spacing → Spacing} {c : Part} {ε C H θ e M : ℝ}
    {V : Observable} {s t₀ : ℕ}

local notation "w" => antipodal ν Δ c V

/-- The leading coefficient of a growing template times the reference factor
at its own width tends to one. -/
theorem template_limit (h : Reference ν Δ c ε H V s t₀)
    (htol : Tolerance ε C H θ e) (hf : FiniteComparison ν Δ c ε C)
    (hs : TemplateStart ν Δ B z c ε M) :
    Tendsto (fun R : ℕ+ =>
      leading ν Δ c w (template Δ B z R (polarization c)) * w R.val) atTop (𝓝 1) := by
  refine tendsto_of_scaled (h.slow htol.height hf) h.eventually_pos ?_
  intro a ha
  have hH := htol.height
  let A := |M| + 2 * H * 2 + 1
  have hA : 0 < A := by unfold A; positivity
  let d := min 1 (a / A)
  have hd : 0 < d := lt_min one_pos (div_pos ha hA)
  have hdA : d * A ≤ a := (le_div_iff₀ hA).mp (min_le_right _ _)
  obtain ⟨K₀, hK₀, hstep⟩ := h.uniform htol hf hd
  obtain ⟨K, hK, hstart⟩ := hs d hd K₀
  refine ⟨K * 16, Nat.mul_pos (hK₀.trans_le hK) (by decide), ?_⟩
  filter_upwards [hstart, tendsto_PNat_val_atTop_atTop.eventually (eventually_ge_atTop s)]
    with R hR hRs
  let X := template Δ B z R (polarization c)
  let r := 16 * R.val
  let t := K * r
  let y := antipodal ν Δ c X t
  have h₁ : PredictionBound ε r t X M := hR.1
  have h₂ : |y - 1| ≤ d := hR.2
  have hy : |y| ≤ 2 := by
    have he : d ≤ 1 := min_le_left _ _
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h₂).1], by linarith [(abs_le.mp h₂).2]⟩
  have hr : R.val ≤ r := Nat.le_mul_of_pos_left _ (by decide)
  have h₃ := (hstep r (hRs.trans hr) t (Nat.mul_le_mul_right r hK) X
    (admissible_template Δ B z R c)
    (dependsOn_box_mono hr (template_dependsOn _ _ _ _ _)) M h₁).1
  rw [Nat.mul_assoc]
  change |leading ν Δ c w X * w t - 1| ≤ a
  calc
    _ ≤ |leading ν Δ c w X * w t - y| + |y - 1| := abs_sub_le _ _ _
    _ ≤ d * (M + 2 * H * |y|) + d := add_le_add h₃ h₂
    _ = d * (M + 2 * H * |y| + 1) := by ring
    _ ≤ d * A := mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add (le_abs_self M)
        (mul_le_mul_of_nonneg_left hy (by positivity))) _) hd.le
    _ ≤ a := hdA

end Reference
end Calibration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
