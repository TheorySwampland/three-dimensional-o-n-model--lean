module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Zone

/-! The mesh threshold can depend on all radii in a finite mixture.
Every site of nonzero weight then belongs to one of their regions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter
open Cloud (Stage mesh_limit)
open Lower (zone mix mass mix_mem window_mem)
open Return (Tail)
open Replica.Free (Dose)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

structure Thin (U : Tail) {ι : Type*} (L : Filter ι) (a : ι → Stage) (v : ι → Dose) : Prop where
  stage : Tendsto a L (Orbit.stage U : Filter Stage)
  pos : ∀ᶠ i in L, 0 ≤ v i
  small : Tendsto (fun i => mass (v i)) L (𝓝 0)
  near : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, ∀ j ∈ (v i).support, ‖point (a i).2 j‖ ≤ ε

variable (q : Cycle)

theorem phase_region (Δ : ℝ) :
    ∀ᶠ p in q.phase, 0 < p.1 ∧ ∀ i ∈ (zone Δ p.1).sites p.2.2,
      point p.2.2 i ∈ (zone Δ p.1).region := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [q.radial_pos] with r hr
  have hw : 0 < (zone Δ r).width := div_pos hr (by norm_num)
  filter_upwards [(mesh_limit.mono_left (cluster_le q.main)).eventually ((zone Δ r).in_region hw)]
    with a ha
  exact ⟨hr, ha⟩

theorem mix_region (Δ : ℝ) :
    ∀ᶠ t in q.spread, ∀ i ∈ (mix Δ t.1 t.2).support,
      ∃ r ∈ t.1, point t.2.2 i ∈ (zone Δ r).region := by
  have hs := q.spread_all (P := fun r a =>
    0 < r ∧ ∀ i ∈ (zone Δ r).sites a.2, point a.2 i ∈ (zone Δ r).region) (phase_region q Δ)
  filter_upwards [hs] with t ht i hi
  obtain ⟨r,hr,hi⟩ := mix_mem hi
  exact ⟨r,hr,(ht r hr).2 i (window_mem hi)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
