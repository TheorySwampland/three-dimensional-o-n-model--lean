module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Site.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! Evaluate the short legs at moving lattice sites before averaging.
In the contact term the two atoms have distinct limits, so their
packets can be joined with no smoothness assumption on either atom. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le spot atom Packet packet_atom)
open NonGaussian.Harmonic.Spatial (point)
open Pole (tip leg)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {b : ℕ → ℝ}

private theorem ne_zero_of_time {x : Point 2} (hx : 0 < x 0) : x ≠ 0 :=
  fun he => hx.ne' (congrFun he 0)

theorem ref_atom (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x))
    (hx : 0 < x 0) (ht : x 0 < 1) :
    Tendsto (fun a : Stage => ref ν z a (atom (i a)) / powerKernel Δ 0 (point a.2 (i a)))
      (cluster : Filter Stage) (𝓝 (leg ν z Δ tip x)) := by
  have hn : Packet (cluster : Filter Stage) (fun a => [atom (i a), spot tip a]) [x,tip] :=
    (packet_atom hi).snoc ((Cloud.smooth_spot tip).mono cluster_le)
  have hxt := ht.trans_eq Pole.tip_apply.symm
  have he := pair_limit h hg hu hc hn hx (hx.trans hxt) (fun e => hxt.ne (congrFun e 0))
  exact he.div (tendsto_origin Δ hi (ne_zero_of_time hx))
    (powerKernel_pos Δ (ne_zero_of_time hx).symm).ne'

theorem single_atom (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) {c : ℝ} {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x))
    (hx : 0 < x 0) (ht : x 0 < 2*c) :
    Tendsto (fun a : Stage => single ν z c a (atom (i a)) / powerKernel Δ 0 (point a.2 (i a)))
      (cluster : Filter Stage) (𝓝 (leg ν z Δ (image c) x)) := by
  have hxt := ht.trans_eq (image_apply c).symm
  have hne : image c ≠ x := fun e => hxt.ne' (congrFun e 0)
  have hm := ((Cloud.packet_points [0]).mono cluster_le).mirror cluster_le (wall c)
  have hn := hm.append (packet_atom hi) cluster_le
    (show [image c].Disjoint [x] by simp [hne.symm])
  have he := pair_limit h hg hu hc (x := image c) (y := x) hn (hx.trans hxt) hx hne
  rw [Cloud.joint_perm ν z (List.Perm.refl [0,0]) (List.Perm.swap x (image c) [])] at he
  exact he.div (tendsto_origin Δ hi (ne_zero_of_time hx))
    (powerKernel_pos Δ (ne_zero_of_time hx).symm).ne'

theorem contact_atom (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) {i j : Stage → Site} {x y : Point 2}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x))
    (hj : Tendsto (fun a : Stage => point a.2 (j a)) (cluster : Filter Stage) (𝓝 y))
    (hx : 0 < x 0) (hy : 0 < y 0) (hne : x ≠ y) :
    Tendsto (fun a : Stage => contact ν z a (atom (i a)) (atom (j a)) /
      powerKernel Δ 0 (point a.2 (i a)) / powerKernel Δ 0 (point a.2 (j a)))
      (cluster : Filter Stage) (𝓝 (leg ν z Δ x y / powerKernel Δ 0 x)) := by
  have hn := (packet_atom hj).append (packet_atom hi) cluster_le (by simp [hne])
  have he := pair_limit h hg hu hc (x := y) (y := x) hn hy hx hne.symm
  unfold leg
  rw [div_right_comm]
  exact (he.div (tendsto_origin Δ hi (ne_zero_of_time hx))
    (powerKernel_pos Δ (ne_zero_of_time hx).symm).ne').div
    (tendsto_origin Δ hj (ne_zero_of_time hy)) (powerKernel_pos Δ (ne_zero_of_time hy).symm).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
