module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Site.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Plane
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! The two moving sites and their reflections lie between the
endpoints of one slab. Resolve the two repeated endpoint labels on
the selected tail before shrinking the splitting width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage packet_atom packet_points atom)
open Collision.Lower (wall image mirror_apply image_apply tendsto_origin_at cross)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {Γ : Ring.Gauge} {U : Tail}

theorem cross_atom_at (h : SampleAt ν S z μ Γ U)
    {c : ℝ} {i j : Stage → Site} {x y : Point 2}
    (hi : Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hj : Tendsto (fun a => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y))
    (hx : 0 < x 0) (hx' : x 0 < c) (hy : 0 < y 0) (hy' : y 0 < c) :
    Tendsto (fun a => cross ν z c a (atom (i a)) (atom (j a)) /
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

theorem cross_atom (h : Sample ν S z μ Δ U)
    {c : ℝ} {i j : Stage → Site} {x y : Point 2}
    (hi : Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hj : Tendsto (fun a => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y))
    (hx : 0 < x 0) (hx' : x 0 < c) (hy : 0 < y 0) (hy' : y 0 < c) :
    Tendsto (fun a => cross ν z c a (atom (i a)) (atom (j a)) /
      powerKernel Δ 0 (point a.2 (i a)) / powerKernel Δ 0 (point a.2 (j a)))
      (stage U : Filter Stage) (𝓝 (joint U ν z [0,0,(wall c).mirror x] [y,image c,image c] /
        powerKernel Δ 0 x / powerKernel Δ 0 y)) :=
  cross_atom_at h.general hi hj hx hx' hy hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
