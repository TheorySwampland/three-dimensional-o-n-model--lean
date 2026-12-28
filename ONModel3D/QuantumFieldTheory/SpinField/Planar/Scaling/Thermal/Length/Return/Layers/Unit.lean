module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap.Moving

/-! A short leg cancels the two-point coefficient at each sampled site.
This gives a unit edge already at every fixed positive radius. Averaging
over the finite family of radii preserves the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage Cycle)
open Cloud (Stage atom)
open Lower (shortAt mixAt edge edge_sum edge_mix_at zone_ne_at)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {U : Tail} {q : Cycle}

theorem edge_atom_at (h : SampleAt ν S z μ Γ U) {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun a : Stage => edge (ν a.2) z a (atom (i a)) / Γ.kernel 0 (point a.2 (i a)))
      (stage U : Filter Stage) (𝓝 1) := by
  have ht := Return.Gap.moving_pair_at h hi hx.symm
  have hn := (Ring.Control.kernel_pos Γ hx.symm).ne'
  have he := ht.div (tendsto_origin_at h.control hi hx) hn
  rw [div_self hn] at he
  exact he

theorem short_cluster_at (h : SampleAt ν S z μ Γ U) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a : Stage => edge (ν a.2) z a (shortAt Γ r a)) (stage U : Filter Stage) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hs := short_sub_le_at U (Γ := Γ) (F := fun a => edge (ν a.2) z a)
    (c := 1) (M := ε/2) hr (fun a => edge_sum (ν a.2) z a)
    (fun _ hx _ hi => by
      filter_upwards [Metric.tendsto_nhds.mp (edge_atom_at h hi (zone_ne_at hr hx)) _
        (half_pos hε)] with a ha
      rw [Real.dist_eq] at ha
      exact ha.le)
  filter_upwards [hs] with a ha
  rw [Real.dist_eq]
  exact ha.trans_lt (half_lt_self hε)

theorem short_unit_at (h : SelectedAt ν S z μ Γ q) :
    Tendsto (fun p => edge (ν p.2.2) z p.2 (shortAt Γ p.1 p.2)) q.phase (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  rw [Cycle.phase, eventually_curry_iff]
  filter_upwards [q.radial_pos] with r hr
  exact Metric.tendsto_nhds.mp (short_cluster_at h.toSampleAt hr) ε hε

theorem mix_unit_at (h : SelectedAt ν S z μ Γ q) :
    Tendsto (fun p => edge (ν p.2.2) z p.2 (mixAt Γ p.1 p.2)) q.spread (𝓝 1) :=
  (q.mean_limit (F := fun r a => edge (ν a.2) z a (shortAt Γ r a)) (short_unit_at h)).congr
    fun p => (edge_mix_at (ν p.2.2) z Γ p.1 p.2).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
