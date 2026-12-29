module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Equality of complex set integrals along a measurable map determines
all integrals against bounded measurable multipliers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product

open MeasureTheory Filter
open scoped Topology

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {φ : Y → X} {u : X → ℂ} {v : Y → ℂ}

private theorem integral_simple_transport (hφ : Measurable φ)
    (hu : Integrable u μ) (hv : Integrable v ν)
    (h : ∀ s : Set X, MeasurableSet s → (∫ x in s, u x ∂μ) = ∫ y in φ ⁻¹' s, v y ∂ν)
    (g : SimpleFunc X ℂ) :
    Integrable (fun x => g x * u x) μ ∧ Integrable (fun y => g (φ y) * v y) ν ∧
      (∫ x, g x * u x ∂μ) = ∫ y, g (φ y) * v y ∂ν := by
  induction g using SimpleFunc.induction with
  | @const c s hs =>
    let q := SimpleFunc.piecewise s hs (SimpleFunc.const X c) (SimpleFunc.const X 0)
    have hx : (fun x => q x * u x) = s.indicator (fun x => c * u x) := by
      funext x
      by_cases hx : x ∈ s <;> simp [q, SimpleFunc.piecewise_apply, hx]
    have hy : (fun y => q (φ y) * v y) = (φ ⁻¹' s).indicator (fun y => c * v y) := by
      funext y
      by_cases hy : φ y ∈ s <;> simp [q, SimpleFunc.piecewise_apply, hy]
    change Integrable (fun x => q x * u x) μ ∧ Integrable (fun y => q (φ y) * v y) ν ∧ _
    rw [hx, hy, integral_indicator hs, integral_indicator (hφ hs)]
    refine ⟨(hu.const_mul c).indicator hs, (hv.const_mul c).indicator (hφ hs), ?_⟩
    rw [integral_const_mul, integral_const_mul, h s hs]
  | @add g k _ hg hk =>
    simp only [add_apply, add_mul]
    refine ⟨hg.1.add hk.1, hg.2.1.add hk.2.1, ?_⟩
    rw [integral_add hg.1 hk.1, integral_add hg.2.1 hk.2.1, hg.2.2, hk.2.2]

theorem integral_transport (hφ : Measurable φ) (hu : Integrable u μ) (hv : Integrable v ν)
    (h : ∀ s : Set X, MeasurableSet s → (∫ x in s, u x ∂μ) = ∫ y in φ ⁻¹' s, v y ∂ν)
    {f : X → ℂ} (hf : Measurable f) (hb : ∃ K : ℝ, ∀ x, ‖f x‖ ≤ K) :
    (∫ x, f x * u x ∂μ) = ∫ y, f (φ y) * v y ∂ν := by
  obtain ⟨K, hK⟩ := hb
  let B : Set ℂ := {z | ‖z‖ ≤ max K 0}
  have h0 : (0 : ℂ) ∈ B := by simp [B]
  let a := SimpleFunc.approxOn f hf B 0 h0
  have hab (n : ℕ) (x : X) : ‖a n x‖ ≤ max K 0 :=
    SimpleFunc.approxOn_mem hf h0 n x
  have ha (x : X) : Tendsto (fun n => a n x) atTop (𝓝 (f x)) :=
    SimpleFunc.tendsto_approxOn hf h0 (subset_closure ((hK x).trans (le_max_left K 0)))
  have hleft : Tendsto (fun n => ∫ x, a n x * u x ∂μ) atTop (𝓝 (∫ x, f x * u x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => max K 0 * ‖u x‖)
      (fun n => (a n).measurable.aestronglyMeasurable.mul hu.aestronglyMeasurable)
      (hu.norm.const_mul _) ?_ ?_
    · exact fun n => ae_of_all _ fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hab n x) (norm_nonneg _)
    · exact ae_of_all _ fun x => (ha x).mul tendsto_const_nhds
  have hright : Tendsto (fun n => ∫ y, a n (φ y) * v y ∂ν) atTop (𝓝 (∫ y, f (φ y) * v y ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y => max K 0 * ‖v y‖)
      (fun n => ((a n).measurable.comp hφ).aestronglyMeasurable.mul hv.aestronglyMeasurable)
      (hv.norm.const_mul _) ?_ ?_
    · exact fun n => ae_of_all _ fun y => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hab n (φ y)) (norm_nonneg _)
    · exact ae_of_all _ fun y => (ha (φ y)).mul tendsto_const_nhds
  exact tendsto_nhds_unique hleft (hright.congr fun n => (integral_simple_transport hφ hu hv h (a n)).2.2.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
end
