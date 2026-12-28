module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Result.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Site.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! Two-point tests at a stage reduce to the corresponding leg ratios. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open Cloud (Stage spot atom Packet packet_atom)
open NonGaussian.Harmonic.Spatial (point)
open Collision.Lower (ref single contact wall image image_apply)
open Pole (tip)
open Leg (legAt)
open FirstZero.Orbit (stage cluster_le stage_le)
open Replica.Free (Dose)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Γ : Ring.Gauge} {U : Tail}

theorem pair_limit_at (h : SampleAt ν S z μ Γ U) {N : Stage → List Dose} {x y : Point 2}
    (hn : Packet (stage U : Filter Stage) N [x,y])
    (hx : 0 < x 0) (hy : 0 < y 0) (hne : x ≠ y) :
    Tendsto (fun a => (Cloud.table (ν a.2) z a.2 [spot 0 a, spot 0 a] (N a)).re)
      (stage U : Filter Stage) (𝓝 (joint U ν z [0,0] [x,y])) := by
  obtain ⟨w,hw⟩ := Cloud.isolated_left (x := 0) (U := []) (V := [x,y]) (by simp [hx,hy])
  have he := resolved_one_at h hw (by simp [hne]) 2
  exact Readout.tendsto_on he h.toSnapshot ((Cloud.packet_points [0,0]).mono (cluster_le U))
    hn (stage_le U) (hw.replicate_disjoint (by simp) 2)

private theorem ne_zero_of_time {x : Point 2} (hx : 0 < x 0) : x ≠ 0 :=
  fun he => hx.ne' (congrFun he 0)

theorem ref_atom_at (h : SampleAt ν S z μ Γ U) {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a : Stage => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (hx : 0 < x 0) (ht : x 0 < 1) :
    Tendsto (fun a : Stage => ref (ν a.2) z a (atom (i a)) / Γ.kernel 0 (point a.2 (i a)))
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
    Tendsto (fun a : Stage => single (ν a.2) z c a (atom (i a)) / Γ.kernel 0 (point a.2 (i a)))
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
    Tendsto (fun a : Stage => contact (ν a.2) z a (atom (i a)) (atom (j a)) /
      Γ.kernel 0 (point a.2 (i a)) / Γ.kernel 0 (point a.2 (j a)))
      (stage U : Filter Stage) (𝓝 (legAt U ν z Γ x y / Γ.kernel 0 x)) := by
  have hn := (packet_atom hj).append (packet_atom hi) (cluster_le U) (by simp [hne])
  have he := pair_limit_at h (x := y) (y := x) hn hy hx hne.symm
  unfold legAt
  rw [div_right_comm]
  exact (he.div (tendsto_origin_at h.control hi (ne_zero_of_time hx))
    (Ring.Control.kernel_pos Γ (ne_zero_of_time hx).symm).ne').div
    (tendsto_origin_at h.control hj (ne_zero_of_time hy)) (Ring.Control.kernel_pos Γ (ne_zero_of_time hy).symm).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layers
