module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Log
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Extracting an infinitesimal common motion from a uniform comparison

Successive one-variable estimates only use a second derivative in the
last variable of each step. No interchange of mixed derivatives is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

/-- A derivative with a bounded second derivative on the unit interval. -/
structure Step (f : ℝ → ℝ) (d B : ℝ) : Prop where
  diff : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f x
  value : deriv f 0 = d
  next : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (deriv f) x
  bound : ∀ x ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv f) x| ≤ B

variable {f : ℝ → ℝ} {d B E t : ℝ}

private theorem interval {t : ℝ} (ht : t ≤ 1) :
    Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 1 :=
  Set.Icc_subset_Icc_right ht

private theorem step_slope {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ f x) :
    ∃ x ∈ Set.Ioo 0 t, deriv f x = (f t - f 0) / t := by
  have hc : ContinuousOn f (Set.Icc 0 t) :=
    fun x hx => (hd x (interval hu hx)).continuousAt.continuousWithinAt
  simpa only [sub_zero] using exists_hasDerivAt_eq_slope f (deriv f) ht hc
    (fun x hx => (hd x (interval hu (Set.Ioo_subset_Icc_self hx))).hasDerivAt)

theorem Step.estimate (h : Step f d B) (hB : 0 ≤ B)
    (ht : 0 < t) (hu : t ≤ 1) (he : |f t - f 0| ≤ E) :
    |d| ≤ E / t + B * t := by
  obtain ⟨x, hx, hp⟩ := step_slope ht hu h.diff
  obtain ⟨z, hz, hq⟩ := step_slope hx.1 (hx.2.le.trans hu) h.next
  have ha := h.bound z ⟨hz.1.le, (hz.2.trans hx.2).le.trans hu⟩
  rw [hq, abs_div, abs_of_pos hx.1, div_le_iff₀ hx.1, h.value] at ha
  have hb : |deriv f x| ≤ E / t := by
    rw [hp, abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right he ht.le
  rw [show d = deriv f x - (deriv f x - d) by ring]
  exact (abs_sub _ _).trans (add_le_add hb
    (ha.trans (mul_le_mul_of_nonneg_left hx.2.le hB)))

theorem Step.uniform (h : Step f d B) (hB : 0 ≤ B) (ht : 0 < t) (hu : t ≤ 1)
    (he : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ E) : |d| ≤ 2 * E / t + B * t := by
  refine h.estimate hB ht hu ?_
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (he t ⟨ht.le, hu⟩) (he 0 ⟨le_rfl, zero_le_one⟩))

theorem double_step {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ}
    (h₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, Step (F x) (G x) B) (h₂ : Step G d B)
    (hB : 0 ≤ B) (ht : 0 < t) (hu : t ≤ 1)
    (he : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, |F x y - F x 0| ≤ E) :
    |d| ≤ 2 * E / t ^ 3 + 3 * B * t := by
  refine (h₂.uniform hB ht hu fun x hx =>
    (h₁ x hx).estimate hB (pow_pos ht 2) (pow_le_one₀ ht.le hu)
      (he x hx _ ⟨(pow_pos ht 2).le, pow_le_one₀ ht.le hu⟩)).trans_eq ?_
  field_simp
  ring

theorem triple_step {F : ℝ → ℝ → ℝ → ℝ} {G : ℝ → ℝ → ℝ} {H : ℝ → ℝ}
    (h₁ : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, Step (F x y) (G x y) B)
    (h₂ : ∀ x ∈ Set.Icc (0 : ℝ) 1, Step (G x) (H x) B) (h₃ : Step H d B)
    (hB : 0 ≤ B) (ht : 0 < t) (hu : t ≤ 1)
    (he : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      ∀ z ∈ Set.Icc (0 : ℝ) 1, |F x y z - F x y 0| ≤ E) :
    |d| ≤ 4 * E / t ^ 7 + 7 * B * t := by
  refine (h₃.uniform hB ht hu fun x hx =>
    double_step (h₁ x hx) (h₂ x hx) hB (pow_pos ht 2) (pow_le_one₀ ht.le hu)
      (he x hx)).trans_eq ?_
  field_simp
  ring

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
