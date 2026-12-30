module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Transport
import Mathlib.Tactic.Linarith

/-! Signed convergence under a moving bound with convergent total
mass. Truncation by twice the final bound handles a moving contact
without a pointwise envelope common to all its positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {l : Filter ι} [l.IsCountablyGenerated] {F G : ι → X → ℝ} {f g : X → ℝ}

theorem dominated_moving
    (hi : ∀ᶠ i in l, Integrable (F i) μ ∧ Integrable (G i) μ)
    (hj : Integrable f μ) (hk : Integrable g μ)
    (hb : ∀ᶠ i in l, ∀ᵐ x ∂μ, |F i x| ≤ G i x)
    (hc : ∀ᵐ x ∂μ, |f x| ≤ g x)
    (hf : ∀ᵐ x ∂μ, Tendsto (fun i => F i x) l (𝓝 (f x)))
    (hg : ∀ᵐ x ∂μ, Tendsto (fun i => G i x) l (𝓝 (g x)))
    (ht : Tendsto (fun i => ∫ x, G i x ∂μ) l (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  let h (i : ι) (x : X) := min (G i x + g x - |F i x - f x|) (2 * g x)
  have hm : ∀ᶠ i in l, AEStronglyMeasurable (h i) μ := by
    filter_upwards [hi] with i hi'
    exact (((hi'.2.aemeasurable.add hk.aemeasurable).sub
      (hi'.1.aemeasurable.sub hj.aemeasurable).abs).min
        (hk.const_mul 2).aemeasurable).aestronglyMeasurable
  have hu : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖h i x‖ ≤ 2 * g x := by
    filter_upwards [hb] with i hb'
    filter_upwards [hb', hc] with x hx hx'
    have h₁ := (abs_nonneg _).trans hx'
    have h₂ := (abs_sub _ _).trans (add_le_add hx hx')
    rw [Real.norm_of_nonneg (show 0 ≤ h i x from le_min (sub_nonneg.mpr h₂)
      (mul_nonneg zero_le_two h₁))]
    exact min_le_right _ _
  have hv : Tendsto (fun i => ∫ x, h i x ∂μ) l (𝓝 (∫ x, 2 * g x ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ hm hu (hk.const_mul 2) ?_
    filter_upwards [hf, hg] with x hx hy
    simpa only [h, sub_self, abs_zero, sub_zero, ← two_mul, min_self] using
      ((hy.add_const (g x)).sub (hx.sub_const (f x)).abs).min (tendsto_const_nhds (x := 2 * g x))
  have hw := (ht.add_const (∫ x, g x ∂μ)).sub hv
  rw [integral_const_mul, ← two_mul, sub_self] at hw
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
      (.of_forall fun _ => norm_nonneg _) ?_)
  filter_upwards [hi, hm, hu] with i hi' hm' hu'
  have hh := (hk.const_mul 2).mono' hm' hu'
  have ha : Integrable (fun x => G i x + g x) μ := hi'.2.add hk
  rw [← integral_sub hi'.1 hj, ← integral_add hi'.2 hk, ← integral_sub ha hh]
  refine norm_integral_le_of_norm_le (ha.sub' hh) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact le_sub_comm.mpr (min_le_left _ _)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
