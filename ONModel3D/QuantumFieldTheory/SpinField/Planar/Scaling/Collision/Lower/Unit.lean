module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Mean
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Linear.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Site.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Symmetry

/-! A short leg cancels the two-point coefficient at each sampled site.
This gives a unit edge already at every fixed positive radius. Averaging
over the finite family of radii preserves the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le spot atom)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem edge_sum (ν : State) (z : UnitFn) (a : Stage) (v : Dose) :
    edge ν z a v = Cloud.sum v (fun i => edge ν z a (atom i)) :=
  table_sum ν z a.2 [spot 0 a] [] v

theorem edge_atom (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x)) (hx : x ≠ 0) :
    Tendsto (fun a => edge ν z a (atom (i a)) / powerKernel Δ 0 (point a.2 (i a)))
      (cluster : Filter Stage) (𝓝 1) := by
  have hr := Cloud.readout_of_nodup h (X := [0]) (Y := [x]) (by simp [hx.symm])
  rw [Spot.list_pair h hu hx.symm] at hr
  have ht := hr.tendsto h hg ((Cloud.packet_points [0]).mono cluster_le)
    (Cloud.packet_atom hi) cluster_le (by simp [hx])
  have hn := (powerKernel_pos Δ hx.symm).ne'
  have he := ht.div (tendsto_origin Δ hi hx) hn
  rw [div_self hn] at he
  exact he

theorem short_cluster (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun a => edge ν z a (short Δ r a)) (cluster : Filter Stage) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hs := short_sub_le (Δ := Δ) (F := edge ν z) (c := 1) (M := ε/2) hr (edge_sum ν z)
    (fun _ hx _ hi => by
      filter_upwards [Metric.tendsto_nhds.mp (edge_atom h hg hu hi (zone_ne hr hx)) _
        (half_pos hε)] with a ha
      rw [Real.dist_eq] at ha
      exact ha.le)
  filter_upwards [hs] with a ha
  rw [Real.dist_eq]
  exact ha.trans_lt (half_lt_self hε)

theorem short_unit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) :
    Tendsto (fun p => edge ν z p.2 (short Δ p.1 p.2)) phase (𝓝 1) :=
  Tendsto.curry (f := fun r a => edge ν z a (short Δ r a))
    (radial_pos.mono fun _ hr => short_cluster h hg hu hr)

theorem edge_mix_at (ν : State) (z : UnitFn) (Γ : Ring.Gauge) (B : Finset ℝ) (a : Stage) :
    edge ν z a (mixAt Γ B a) = mean B (fun r => edge ν z a (shortAt Γ r a)) := by
  rw [edge_sum,sum_mix_at]
  exact congrArg (mean B) (funext fun r => (edge_sum ν z a (shortAt Γ r a)).symm)

theorem edge_mix (ν : State) (z : UnitFn) (Δ : ℝ) (B : Finset ℝ) (a : Stage) :
    edge ν z a (mix Δ B a) = mean B (fun r => edge ν z a (short Δ r a)) :=
  edge_mix_at ν z (Ring.homogeneous Δ) B a

theorem mix_unit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) :
    Tendsto (fun p => edge ν z p.2 (mix Δ p.1 p.2)) spread (𝓝 1) :=
  (mean_limit (F := fun r a => edge ν z a (short Δ r a)) (short_unit h hg hu)).congr
    fun _ => (edge_mix ν z Δ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
