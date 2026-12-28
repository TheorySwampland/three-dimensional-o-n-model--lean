module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Heat

/-! # Gaussian packets on a tangential plane

Finite reflection positivity may be applied before taking the integral.
Approximate the two copies of the identity by the same simple function
and use the integrable product of the radial weights for domination. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

namespace PlaneGram

variable {r : ℝ} {f : Plane → ℝ}

private def cell (r : ℝ) (s : SimpleFunc Plane Plane) (i : ↥s.range) : Plane → ℝ :=
  (s ⁻¹' {i.val}).indicator (heat r)

private theorem cell_integrable (hr : 0 < r) (s : SimpleFunc Plane Plane) (i : ↥s.range) :
    Integrable (cell r s i) :=
  (heat_integrable (by decide : 0 < 2) hr).indicator (s.measurableSet_fiber _)

private theorem cell_sum (r : ℝ) (s : SimpleFunc Plane Plane) (x : Plane)
    (v : Plane → ℝ) : (∑ i : ↥s.range, cell r s i x * v i.val) = heat r x * v (s x) := by
  classical
  rw [Finset.sum_eq_single (⟨s x,s.mem_range_self x⟩ : ↥s.range)]
  · simp [cell]
  · intro i _ hi
    have h : s x ≠ i.val := fun e => hi (Subtype.ext e.symm)
    simp [cell, h]
  · simp

private theorem cell_pair (r : ℝ) (s : SimpleFunc Plane Plane) (p : Plane × Plane)
    (f : Plane → ℝ) :
    (∑ i : ↥s.range, ∑ j : ↥s.range,
      cell r s i p.1 * cell r s j p.2 * f (i.val - j.val)) =
      heat r p.1 * heat r p.2 * f (s p.1 - s p.2) := by
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have he (i : ↥s.range) := cell_sum r s p.2 (fun y => f (i.val - y))
  simp only [he]
  exact cell_sum r s p.1 (fun x => heat r p.2 * f (x - s p.2))

private theorem simple (h : PlaneGram f) (hr : 0 < r) (s : SimpleFunc Plane Plane) :
    0 ≤ ∫ p : Plane × Plane, heat r p.1 * heat r p.2 * f (s p.1 - s p.2) := by
  have hi (i j : ↥s.range) : Integrable (fun p : Plane × Plane =>
      cell r s i p.1 * cell r s j p.2 * f (i.val - j.val)) :=
    ((cell_integrable hr s i).mul_prod (cell_integrable hr s j)).mul_const _
  simp_rw [← cell_pair r s]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), integral_mul_const,
    Measure.volume_eq_prod, integral_prod_mul]
  exact h ↥s.range Subtype.val fun i => ∫ x, cell r s i x

theorem packet (h : PlaneGram f) (hr : 0 < r) (hf : Continuous f)
    {C : ℝ} (hb : ∀ z, |f z| ≤ C) :
    0 ≤ ∫ p : Plane × Plane, heat r p.1 * heat r p.2 * f (p.1 - p.2) := by
  let s := SimpleFunc.approxOn id (measurable_id (α := Plane)) univ 0 (mem_univ _)
  have he (x : Plane) : Tendsto (fun n => s n x) atTop (𝓝 x) :=
    SimpleFunc.tendsto_approxOn measurable_id (mem_univ _) (subset_closure (mem_univ _))
  have hw : Integrable (heat (E := Plane) r) := heat_integrable (by decide) hr
  refine ge_of_tendsto (tendsto_integral_of_dominated_convergence
    (F := fun n (p : Plane × Plane) => heat r p.1 * heat r p.2 * f (s n p.1 - s n p.2))
    (fun p => heat r p.1 * heat r p.2 * C) (fun n => ?_)
    ((hw.mul_prod hw).mul_const C) (fun n => ?_) ?_) (.of_forall fun n => h.simple hr (s n))
  · exact ((((continuous_heat r).comp continuous_fst).mul
      ((continuous_heat r).comp continuous_snd)).measurable.mul
      (hf.measurable.comp (((s n).measurable.comp measurable_fst).sub
        ((s n).measurable.comp measurable_snd)))).aestronglyMeasurable
  · exact .of_forall fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (heat_pos _ _) (heat_pos _ _))]
      exact mul_le_mul_of_nonneg_left (hb _) (mul_pos (heat_pos _ _) (heat_pos _ _)).le
  · exact .of_forall fun p =>
      tendsto_const_nhds.mul ((hf.tendsto _).comp ((he p.1).sub (he p.2)))

end PlaneGram

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
