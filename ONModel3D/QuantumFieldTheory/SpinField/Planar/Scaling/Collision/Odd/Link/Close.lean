module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Geometry

/-! Compactness of the annulus gives one neighborhood of the origin
for all sites in the shell, at all sufficiently fine meshes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter NonGaussian QFTInfra.Foundation
open Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem link_close (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ p w : Site,
      ‖point n p‖ ≤ δ → Between n r w →
      |Ring.link ν z n p w / powerKernel Δ 0 (point n w) - 1| ≤ γ := by
  simp only [eventually_atTop]
  by_contra! bad
  let t (k : ℕ) := 1 / ((k : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v hv p w hp hw hb using fun k : ℕ => bad (t k) (by unfold t; positivity) k
  have hv' : Tendsto v atTop atTop := tendsto_atTop_mono hv tendsto_id
  have hp' : Tendsto (fun k => point (v k) (p k)) atTop (𝓝 0) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ ht)
    intro k
    rw [dist_zero_right]
    exact hp k
  obtain ⟨y, _, φ, hφ, hy⟩ := (isCompact_closedBall (0 : Point 2) (2*r)).tendsto_subseq
    (x := fun k => point (v k) (w k)) (fun k => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (hw k).upper))
  have hl : r/2 ≤ ‖y‖ := ge_of_tendsto' hy.norm fun k => (hw (φ k)).lower
  have hxy : 0 ≠ y := (norm_pos_iff.mp ((half_pos hr).trans_le hl)).symm
  have hd := radius_pos (sub_ne_zero.mpr hxy)
  have hc : ContinuousAt (powerKernel Δ 0) y :=
    (radius_continuous.comp (continuous_const.sub continuous_id)).continuousAt.rpow_const
      (.inl hd.ne')
  have hk : powerKernel Δ 0 y ≠ 0 := (Ring.factor_pos Δ hd).ne'
  have he := Ring.tendsto_link_of h hg hxy (hv'.comp hφ.tendsto_atTop)
    (X := p ∘ φ) (Y := w ∘ φ) (hp'.comp hφ.tendsto_atTop) hy
  have hq := he.div (hc.tendsto.comp hy) hk
  rw [div_self hk] at hq
  obtain ⟨k, hk'⟩ := (Metric.tendsto_nhds.mp hq γ hγ).exists
  rw [Real.dist_eq] at hk'
  exact (hb (φ k)).not_ge hk'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
