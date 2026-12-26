module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Sampling
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! The opposite-charge pair on two shrinking windows at distinct centers.
The windows are normalized separately, with no comparison of their widths. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {μ : FieldLaw 2} {Δ : ℝ} {x y : Point 2} {f g : ℕ → RealTest}

theorem Concentrates.eventually_near (hf : Concentrates f x) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j in atTop, ∀ u, f j u ≠ 0 → dist u x < δ := by
  filter_upwards [hf.2 δ hδ] with j hj u hu
  rw [dist_eq_norm]
  exact (norm_le_radius _).trans_lt (hj u (subset_tsupport _ hu))

/-- The unit covariance is continuous off the diagonal, hence shrinking
positive test pairs sample its kernel at their two centers. -/
theorem pair_tendsto_of_concentrates (hu : UnitCovariance μ Δ) {x y : Point 2} (hxy : x ≠ y)
    {f g : ℕ → RealTest} (hf : Concentrates f x) (hg : Concentrates g y) :
    Tendsto (fun j => moment μ [f j] [g j]) atTop (𝓝 (powerKernel Δ x y : ℂ)) := by
  let K (u : Point 2 × Point 2) := powerKernel Δ u.1 u.2
  have hc : ContinuousAt K (x, y) :=
    (radius_continuous.comp (continuous_fst.sub continuous_snd)).continuousAt.rpow_const
      (.inl (radius_pos (sub_ne_zero.mpr hxy)).ne')
  let A (j : ℕ) := ∫ u : Point 2 × Point 2, K u * f j u.1 * g j u.2
  have ht : Tendsto A atTop (𝓝 (K (x, y))) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp hc _ (half_pos hε)
    filter_upwards [hf.eventually_near hδ, hg.eventually_near hδ] with j huj hvj
    have he : (∫ u, f j u) * (∫ v, g j v) = 1 := by
      rw [(hf.1 j).2.2, (hg.1 j).2.2, mul_one]
    have h := average_bound (K := K) (c := K (x, y)) (ε := ε / 2)
      (f j).integrable (g j).integrable (hf.1 j).2.1 (hg.1 j).2.1 (hu _ _).1
      (fun u v hfu hgv => by
        rw [← Real.dist_eq]
        exact (hd (by rw [Prod.dist_eq]; exact max_lt (huj u hfu) (hvj v hgv))).le)
      (by rw [he]; exact one_pos)
    rw [he, div_one] at h
    exact h.trans_lt (half_lt_self hε)
  exact ht.ofReal.congr fun j => by rw [moment_singleton, (hu _ _).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
