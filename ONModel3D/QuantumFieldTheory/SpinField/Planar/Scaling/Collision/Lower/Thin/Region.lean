module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! The mesh threshold can depend on all radii in a finite mixture.
Every site of nonzero weight then belongs to one of their regions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter
open Cloud (cluster_le mesh_limit)
open NonGaussian.Harmonic.Spatial (point)

theorem phase_region (Δ : ℝ) :
    ∀ᶠ p in phase, 0 < p.1 ∧ ∀ i ∈ (zone Δ p.1).sites p.2.2,
      point p.2.2 i ∈ (zone Δ p.1).region := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [radial_pos] with r hr
  have hw : 0 < (zone Δ r).width := div_pos hr (by norm_num)
  filter_upwards [(mesh_limit.mono_left cluster_le).eventually ((zone Δ r).in_region hw)]
    with a ha
  exact ⟨hr, ha⟩

theorem mix_region (Δ : ℝ) :
    ∀ᶠ t in spread, ∀ i ∈ (mix Δ t.1 t.2).support,
      ∃ r ∈ t.1, point t.2.2 i ∈ (zone Δ r).region := by
  have hs := spread_all (P := fun r a =>
    0 < r ∧ ∀ i ∈ (zone Δ r).sites a.2, point a.2 i ∈ (zone Δ r).region) (phase_region Δ)
  filter_upwards [hs] with t ht i hi
  obtain ⟨r,hr,hi⟩ := mix_mem hi
  exact ⟨r,hr,(ht r hr).2 i (window_mem hi)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
