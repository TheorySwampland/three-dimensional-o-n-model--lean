module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Selected
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap.Moving
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Site.Pair

/-! A short leg cancels the two-point coefficient at each sampled site.
This gives a unit edge already at every fixed positive radius. Averaging
over the finite family of radii preserves the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage atom)
open Lower (short mix edge edge_sum edge_mix tendsto_origin zone_ne)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail} {q : Cycle}

theorem edge_atom (h : Sample ν S z μ Δ U) {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun a => edge ν z a (atom (i a)) / powerKernel Δ 0 (point a.2 (i a)))
      (stage U : Filter Stage) (𝓝 1) := by
  have ht := Orbit.Gap.moving_pair h hi hx.symm
  have hn := (powerKernel_pos Δ hx.symm).ne'
  have he := ht.div (tendsto_origin Δ hi hx) hn
  rw [div_self hn] at he
  exact he

theorem short_cluster (h : Sample ν S z μ Δ U) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a => edge ν z a (short Δ r a)) (stage U : Filter Stage) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hs := short_sub_le U (Δ := Δ) (F := edge ν z) (c := 1) (M := ε/2) hr (edge_sum ν z)
    (fun _ hx _ hi => by
      filter_upwards [Metric.tendsto_nhds.mp (edge_atom h hi (zone_ne hr hx)) _
        (half_pos hε)] with a ha
      rw [Real.dist_eq] at ha
      exact ha.le)
  filter_upwards [hs] with a ha
  rw [Real.dist_eq]
  exact ha.trans_lt (half_lt_self hε)

theorem short_unit (h : Selected ν S z μ Δ q) :
    Tendsto (fun p => edge ν z p.2 (short Δ p.1 p.2)) q.phase (𝓝 1) :=
  Tendsto.curry (f := fun r a => edge ν z a (short Δ r a))
    (q.radial_pos.mono fun _ hr => short_cluster h.toSample hr)

theorem mix_unit (h : Selected ν S z μ Δ q) :
    Tendsto (fun p => edge ν z p.2 (mix Δ p.1 p.2)) q.spread (𝓝 1) :=
  (q.mean_limit (F := fun r a => edge ν z a (short Δ r a)) (short_unit h)).congr
    fun _ => (edge_mix ν z Δ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
