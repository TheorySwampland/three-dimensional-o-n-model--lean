module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Site.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! With both original sites below the wall, the reflected site lies
strictly between the other site and the reflected origin. The two
endpoint packets may therefore be split in the same slab. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le packet_atom packet_points joint atom)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

theorem cross_atom (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b)
    {c : ℝ} {i j : Stage → Site} {x y : Point 2}
    (hi : Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x))
    (hj : Tendsto (fun a => point a.2 (j a)) (cluster : Filter Stage) (𝓝 y))
    (hx : 0 < x 0) (hx' : x 0 < c) (hy : 0 < y 0) (hy' : y 0 < c) :
    Tendsto (fun a => cross ν z c a (atom (i a)) (atom (j a)) /
      powerKernel Δ 0 (point a.2 (i a)) / powerKernel Δ 0 (point a.2 (j a)))
      (cluster : Filter Stage) (𝓝 (joint ν z [0,0,(wall c).mirror x] [y,image c,image c] /
        powerKernel Δ 0 x / powerKernel Δ 0 y)) := by
  have hx₀ : x ≠ 0 := fun e => hx.ne' (congrFun e 0)
  have hy₀ : y ≠ 0 := fun e => hy.ne' (congrFun e 0)
  have hm : y 0 < (wall c).mirror x 0 := by rw [mirror_apply]; linarith only [hx', hy']
  have ht : (wall c).mirror x 0 < image c 0 := by rw [mirror_apply, image_apply]; linarith only [hx]
  have hmy : (wall c).mirror x ≠ y := fun e => hm.ne' (congrFun e 0)
  have hm₀ : (wall c).mirror x ≠ 0 := fun e => (hy.trans hm).ne' (congrFun e 0)
  have hmi : (wall c).mirror x ≠ image c := fun e => ht.ne (congrFun e 0)
  have hiy : image c ≠ y := fun e => (hm.trans ht).ne' (congrFun e 0)
  have hi₀ : image c ≠ 0 := fun e => (hy.trans (hm.trans ht)).ne' (congrFun e 0)
  have hr := Cloud.resolved_slab h hg hu hc (x := 0) (y := image c)
    (X := [(wall c).mirror x]) (Y := [y]) (hy.trans (hm.trans ht))
    (by simp [hy, hy.trans hm, ht, hm.trans ht]) (by simp [hmy]) 2 2
  have hp : ([0,0] ++ [(wall c).mirror x]).Perm ([(wall c).mirror x] ++ [0,0]) :=
    List.perm_append_comm
  have hn : ([image c,image c] ++ [y]).Perm ([y] ++ [image c,image c]) :=
    List.perm_append_comm
  have he := Cloud.Readout.perm (hr.perm (List.Perm.refl _) hn) hp hn.symm
  have hz := (packet_points [0,0]).mono cluster_le
  have hP := ((packet_atom hi).mirror cluster_le (wall c)).append hz cluster_le
    (by simp [List.Disjoint, hm₀])
  have hN := (hz.mirror cluster_le (wall c)).append (packet_atom hj) cluster_le
    (by simp [List.Disjoint, show (wall c).mirror 0 ≠ y from hiy])
  have hd : ([(wall c).mirror x] ++ [0,0]).Disjoint ([image c,image c] ++ [y]) := by
    simp [List.Disjoint, hmi, hmy, hi₀.symm, hy₀.symm]
  have hl := he.tendsto h hg hP hN cluster_le hd
  exact (hl.div (tendsto_origin Δ hi hx₀) (powerKernel_pos Δ hx₀.symm).ne').div
    (tendsto_origin Δ hj hy₀) (powerKernel_pos Δ hy₀.symm).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
