module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Site.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Result.Basic

/-! The reference, reflected, and contact atoms may move with the
mesh. Their packet limits use the same tail as the two-center leg. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage spot atom Packet packet_atom)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Lower (ref single contact wall image image_apply tendsto_origin_at)
open Pole (tip)
open Leg (leg legAt)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {Γ : Ring.Gauge} {U : Tail}

private theorem ne_zero_of_time {x : Point 2} (hx : 0 < x 0) : x ≠ 0 :=
  fun he => hx.ne' (congrFun he 0)

theorem ref_atom_at (h : SampleAt ν S z μ Γ U) {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hx : 0 < x 0) (ht : x 0 < 1) :
    Tendsto (fun a : Stage => ref ν z a (atom (i a)) / Γ.kernel 0 (point a.2 (i a)))
      (stage U : Filter Stage) (𝓝 (legAt U ν z Γ tip x)) := by
  have hn : Packet (stage U : Filter Stage) (fun a => [atom (i a), spot tip a]) [x,tip] :=
    (packet_atom hi).snoc ((Cloud.smooth_spot tip).mono (cluster_le U))
  have hxt := ht.trans_eq Pole.tip_apply.symm
  have he := pair_limit_at h hn hx (hx.trans hxt) (fun e => hxt.ne (congrFun e 0))
  exact he.div (tendsto_origin_at h.control hi (ne_zero_of_time hx))
    (Ring.Control.kernel_pos Γ (ne_zero_of_time hx).symm).ne'

theorem single_atom_at (h : SampleAt ν S z μ Γ U) {c : ℝ} {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hx : 0 < x 0) (ht : x 0 < 2*c) :
    Tendsto (fun a : Stage => single ν z c a (atom (i a)) / Γ.kernel 0 (point a.2 (i a)))
      (stage U : Filter Stage) (𝓝 (legAt U ν z Γ (image c) x)) := by
  have hxt := ht.trans_eq (image_apply c).symm
  have hne : image c ≠ x := fun e => hxt.ne' (congrFun e 0)
  have hm := ((Cloud.packet_points [0]).mono (cluster_le U)).mirror (cluster_le U) (wall c)
  have hn := hm.append (packet_atom hi) (cluster_le U)
    (show [image c].Disjoint [x] by simp [hne.symm])
  have he := pair_limit_at h (x := image c) (y := x) hn (hx.trans hxt) hx hne
  rw [joint_perm U ν z (List.Perm.refl [0,0]) (List.Perm.swap x (image c) [])] at he
  exact he.div (tendsto_origin_at h.control hi (ne_zero_of_time hx))
    (Ring.Control.kernel_pos Γ (ne_zero_of_time hx).symm).ne'

theorem contact_atom_at (h : SampleAt ν S z μ Γ U) {i j : Stage → Site} {x y : Point 2}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hj : Tendsto (fun a : Stage => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y))
    (hx : 0 < x 0) (hy : 0 < y 0) (hne : x ≠ y) :
    Tendsto (fun a : Stage => contact ν z a (atom (i a)) (atom (j a)) /
      Γ.kernel 0 (point a.2 (i a)) / Γ.kernel 0 (point a.2 (j a)))
      (stage U : Filter Stage) (𝓝 (legAt U ν z Γ x y / Γ.kernel 0 x)) := by
  have hn := (packet_atom hj).append (packet_atom hi) (cluster_le U) (by simp [hne])
  have he := pair_limit_at h (x := y) (y := x) hn hy hx hne.symm
  unfold legAt
  rw [div_right_comm]
  exact (he.div (tendsto_origin_at h.control hi (ne_zero_of_time hx))
    (Ring.Control.kernel_pos Γ (ne_zero_of_time hx).symm).ne').div
    (tendsto_origin_at h.control hj (ne_zero_of_time hy)) (Ring.Control.kernel_pos Γ (ne_zero_of_time hy).symm).ne'

theorem ref_atom (h : Sample ν S z μ Δ U) {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hx : 0 < x 0) (ht : x 0 < 1) :
    Tendsto (fun a : Stage => ref ν z a (atom (i a)) / powerKernel Δ 0 (point a.2 (i a)))
      (stage U : Filter Stage) (𝓝 (leg U ν z Δ tip x)) :=
  ref_atom_at h.general hi hx ht

theorem single_atom (h : Sample ν S z μ Δ U) {c : ℝ} {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hx : 0 < x 0) (ht : x 0 < 2*c) :
    Tendsto (fun a : Stage => single ν z c a (atom (i a)) / powerKernel Δ 0 (point a.2 (i a)))
      (stage U : Filter Stage) (𝓝 (leg U ν z Δ (image c) x)) :=
  single_atom_at h.general hi hx ht

theorem contact_atom (h : Sample ν S z μ Δ U) {i j : Stage → Site} {x y : Point 2}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hj : Tendsto (fun a : Stage => point a.2 (j a)) (stage U : Filter Stage) (𝓝 y))
    (hx : 0 < x 0) (hy : 0 < y 0) (hne : x ≠ y) :
    Tendsto (fun a : Stage => contact ν z a (atom (i a)) (atom (j a)) /
      powerKernel Δ 0 (point a.2 (i a)) / powerKernel Δ 0 (point a.2 (j a)))
      (stage U : Filter Stage) (𝓝 (leg U ν z Δ x y / powerKernel Δ 0 x)) :=
  contact_atom_at h.general hi hj hx hy hne

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers
