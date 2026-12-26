module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cross.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! Reflect the single reading at the lattice plane, then exchange
the signs. Its two descriptions have the same limit along the common
point-splitting filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le packet_atom packet_points joint atom)
open NonGaussian.Harmonic.Spatial (point index grid_limit)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

theorem mirror_leg (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) {c : ℝ} {x : Point 2}
    (hx : 0 < x 0) (hx' : x 0 < c) :
    joint ν z [0,(wall c).mirror x] [image c,image c] / powerKernel Δ 0 x =
      Pole.leg ν z Δ (image c) x := by
  let i : Stage → Site := fun a => index a.2 x
  have hi : Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x) :=
    grid_limit (Cloud.mesh_limit.mono_left cluster_le) tendsto_const_nhds
  have hx₀ : x ≠ 0 := fun e => hx.ne' (congrFun e 0)
  have hm : 0 < (wall c).mirror x 0 := by rw [mirror_apply]; linarith only [hx, hx']
  have ht : (wall c).mirror x 0 < image c 0 := by rw [mirror_apply, image_apply]; linarith only [hx]
  have hmi : (wall c).mirror x ≠ image c := fun e => ht.ne (congrFun e 0)
  have h₀i : 0 ≠ image c := fun e => (hm.trans ht).ne (congrFun e 0)
  have hd : [0,(wall c).mirror x].Disjoint [image c,image c] := by
    simp [List.Disjoint, h₀i, hmi]
  have hr : Cloud.Resolved ν z [0,(wall c).mirror x] [image c,image c] :=
    Cloud.resolved_slab h hg hu hc (x := 0) (y := image c) (X := [(wall c).mirror x])
      (Y := []) (hm.trans ht) (by simp [hm, ht]) (by simp) 1 2
  have hP := ((Cloud.smooth_spot 0).mono cluster_le).cons
    ((packet_atom hi).mirror cluster_le (wall c))
  have hN := ((packet_points [0,0]).mono cluster_le).mirror cluster_le (wall c)
  have hl := (Cloud.Readout.tendsto hr h hg hP hN cluster_le hd).div
    (tendsto_origin Δ hi hx₀) (powerKernel_pos Δ hx₀.symm).ne'
  refine tendsto_nhds_unique_of_eventuallyEq hl
    (single_atom h hg hu hc hi hx (by linarith only [hx, hx'])) (Eventually.of_forall fun a => ?_)
  simp only [Pi.div_apply]
  conv_rhs =>
    rw [single, Cloud.one, ← Cloud.table_mirror_re h.free z a.2 0 ((wall c).height a.2),
      Cloud.table_comm_re]
  simp only [Cloud.value, Cloud.points, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, Replica.Free.mirrorDose_mirrorDose]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
