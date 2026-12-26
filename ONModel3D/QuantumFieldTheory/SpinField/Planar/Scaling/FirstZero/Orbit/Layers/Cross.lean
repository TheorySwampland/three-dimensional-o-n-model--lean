module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Cross.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! Reflect the lattice reading before taking its limit. This identifies
the limits of the direct and reflected descriptions on the same tail. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage packet_atom packet_points)
open Collision.Lower (wall image mirror_apply image_apply tendsto_origin_at single)
open NonGaussian.Harmonic.Spatial (point index grid_limit)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {Γ : Ring.Gauge} {U : Tail}

theorem mirror_leg_at (h : SampleAt ν S z μ Γ U) {c : ℝ} {x : Point 2}
    (hx : 0 < x 0) (hx' : x 0 < c) :
    joint U ν z [0,(wall c).mirror x] [image c,image c] / Γ.kernel 0 x =
      Leg.legAt U ν z Γ (image c) x := by
  let i : Stage → Site := fun a => index a.2 x
  have hi : Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x) :=
    grid_limit (Cloud.mesh_limit.mono_left (cluster_le U)) tendsto_const_nhds
  have hx₀ : x ≠ 0 := fun e => hx.ne' (congrFun e 0)
  have hm : 0 < (wall c).mirror x 0 := by rw [mirror_apply]; linarith only [hx, hx']
  have ht : (wall c).mirror x 0 < image c 0 := by rw [mirror_apply, image_apply]; linarith only [hx]
  have hmi : (wall c).mirror x ≠ image c := fun e => ht.ne (congrFun e 0)
  have h₀i : 0 ≠ image c := fun e => (hm.trans ht).ne (congrFun e 0)
  have hd : [0,(wall c).mirror x].Disjoint [image c,image c] := by
    simp [List.Disjoint, h₀i, hmi]
  have hr : Resolved U ν z [0,(wall c).mirror x] [image c,image c] :=
    resolved_slab_at h (x := 0) (y := image c) (X := [(wall c).mirror x])
      (Y := []) (hm.trans ht) (by simp [hm, ht]) (by simp) 1 2
  have hP := ((Cloud.smooth_spot 0).mono (cluster_le U)).cons
    ((packet_atom hi).mirror (cluster_le U) (wall c))
  have hN := ((packet_points [0,0]).mono (cluster_le U)).mirror (cluster_le U) (wall c)
  have hl := (Readout.tendsto_on hr h.toSnapshot hP hN (stage_le U) hd).div
    (tendsto_origin_at h.control hi hx₀) (Ring.Control.kernel_pos Γ hx₀.symm).ne'
  refine tendsto_nhds_unique_of_eventuallyEq hl
    (single_atom_at h hi hx (by linarith only [hx, hx'])) (Eventually.of_forall fun a => ?_)
  simp only [Pi.div_apply]
  conv_rhs =>
    rw [single, Cloud.one, ← Cloud.table_mirror_re h.free z a.2 0 ((wall c).height a.2),
      Cloud.table_comm_re]
  simp only [Cloud.value, Cloud.points, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, Replica.Free.mirrorDose_mirrorDose]
  rfl

theorem mirror_leg (h : Sample ν S z μ Δ U) {c : ℝ} {x : Point 2}
    (hx : 0 < x 0) (hx' : x 0 < c) :
    joint U ν z [0,(wall c).mirror x] [image c,image c] / powerKernel Δ 0 x =
      Leg.leg U ν z Δ (image c) x :=
  mirror_leg_at h.general hx hx'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
