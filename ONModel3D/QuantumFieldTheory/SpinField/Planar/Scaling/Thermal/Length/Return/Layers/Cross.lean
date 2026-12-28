module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Descent.Single
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Surface.Lattice.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! The mixed atom and the mirrored leg are readings of the same reflected sample. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage stage_le cluster_le)
open Cloud (Stage packet_atom packet_points atom)
open Collision.Lower (wall image mirror_apply image_apply single cross)
open NonGaussian.Harmonic.Spatial (point index grid_limit)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge} {U : Tail}

theorem cross_atom_at (h : SampleAt ν S z μ Γ U)
    {c : ℝ} {i j : Stage → Site} {x y : Point 2}
    (hi : Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hj : Tendsto (fun a => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y))
    (hx : 0 < x 0) (hx' : x 0 < c) (hy : 0 < y 0) (hy' : y 0 < c) :
    Tendsto (fun a => cross (ν a.2) z c a (atom (i a)) (atom (j a)) /
      Γ.kernel 0 (point a.2 (i a)) / Γ.kernel 0 (point a.2 (j a)))
      (stage U : Filter Stage) (𝓝 (joint U ν z [0,0,(wall c).mirror x] [y,image c,image c] /
        Γ.kernel 0 x / Γ.kernel 0 y)) := by
  have hx₀ : x ≠ 0 := fun e => hx.ne' (congrFun e 0)
  have hy₀ : y ≠ 0 := fun e => hy.ne' (congrFun e 0)
  have hm : y 0 < (wall c).mirror x 0 := by rw [mirror_apply]; linarith only [hx', hy']
  have ht : (wall c).mirror x 0 < image c 0 := by rw [mirror_apply, image_apply]; linarith only [hx]
  have hmy : (wall c).mirror x ≠ y := fun e => hm.ne' (congrFun e 0)
  have hm₀ : (wall c).mirror x ≠ 0 := fun e => (hy.trans hm).ne' (congrFun e 0)
  have hmi : (wall c).mirror x ≠ image c := fun e => ht.ne (congrFun e 0)
  have hiy : image c ≠ y := fun e => (hm.trans ht).ne' (congrFun e 0)
  have hi₀ : image c ≠ 0 := fun e => (hy.trans (hm.trans ht)).ne' (congrFun e 0)
  have hr := resolved_slab_at h (x := 0) (y := image c)
    (X := [(wall c).mirror x]) (Y := [y]) (hy.trans (hm.trans ht))
    (by simp [hy, hy.trans hm, ht, hm.trans ht]) (by simp [hmy]) 2 2
  have hp : ([0,0] ++ [(wall c).mirror x]).Perm ([(wall c).mirror x] ++ [0,0]) :=
    List.perm_append_comm
  have hn : ([image c,image c] ++ [y]).Perm ([y] ++ [image c,image c]) :=
    List.perm_append_comm
  have he := Readout.perm (hr.perm (List.Perm.refl _) hn) hp hn.symm
  have hz := (packet_points [0,0]).mono (cluster_le U)
  have hP := ((packet_atom hi).mirror (cluster_le U) (wall c)).append hz (cluster_le U)
    (by simp [List.Disjoint, hm₀])
  have hN := (hz.mirror (cluster_le U) (wall c)).append (packet_atom hj) (cluster_le U)
    (by simp [List.Disjoint, show (wall c).mirror 0 ≠ y from hiy])
  have hd : ([(wall c).mirror x] ++ [0,0]).Disjoint ([image c,image c] ++ [y]) := by
    simp [List.Disjoint, hmi, hmy, hi₀.symm, hy₀.symm]
  have hl := he.tendsto_on h.toSnapshot hP hN (stage_le U) hd
  exact (hl.div (tendsto_origin_at h.control hi hx₀) (Ring.Control.kernel_pos Γ hx₀.symm).ne').div
    (tendsto_origin_at h.control hj hy₀) (Ring.Control.kernel_pos Γ hy₀.symm).ne'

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
    rw [single, Cloud.one, ← Active.table_mirror_re (h.free a.2) z a.2 0 ((wall c).height a.2),
      Cloud.table_comm_re]
  simp only [Cloud.value, Cloud.points, List.map_cons, List.map_nil, List.nil_append,
    List.cons_append, Replica.Free.mirrorDose_mirrorDose]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
