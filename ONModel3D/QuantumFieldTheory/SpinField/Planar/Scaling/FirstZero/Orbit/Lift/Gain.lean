module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Gain.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Layers.Transfer.Average
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Gain

/-! Replacing one leg by the marked site on either side preserves the
same pure-cluster limit. At a fixed radius the marked site limits to an
actual point of the zone, which is only required to be near the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift

open Collision Filter QFTInfra.Foundation
open Return (Tail)
open Cloud (Stage spot atom Packet)
open Collision.Lower (wall image zone)
open Collision.Vertical (gain marked_close)
open List (replicate)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ c : ℝ} {q : Cycle}

private theorem marked_packet {U : Tail} {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a => point a.2 (i a)) (stage U : Filter Stage) (𝓝 x))
    (j : ℕ) (s : Bool) :
    Packet (stage U : Filter Stage)
      (fun a => (if s then atom (i a) else spot 0 a) :: replicate j (spot 0 a))
      ((if s then x else 0) :: replicate j 0) := by
  have hs := (Cloud.smooth_spot 0).mono (cluster_le U)
  induction j with
  | zero =>
    cases s
    · exact hs.replicate 1
    · exact Cloud.packet_atom hi
  | succ j ih =>
    simpa only [List.cons_append,List.replicate_succ'] using ih.snoc hs

theorem gain_limit_at (h : SelectedAt ν S z μ Γ q) (hc : 0 < c) (j : ℕ) (s t : Bool) :
    Tendsto (fun p => gain ν z c p.1.2 j
      (if s then atom p.2 else spot 0 p.1.2) (if t then atom p.2 else spot 0 p.1.2))
      (sample q 0) (𝓝 (reading μ (j+1) 0 (image c))) := by
  have hne : 0 ≠ image c := by
    have ht : 0 < image c 0 := (mul_pos zero_lt_two hc).trans_eq (Lower.image_apply c).symm
    exact fun he => ht.ne (congrFun he 0)
  have hd : (replicate (j+1) 0).Disjoint (replicate (j+1) (image c)) := by
    intro x hx hy
    exact hne ((List.eq_of_mem_replicate hx).symm.trans (List.eq_of_mem_replicate hy))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := transfer_near_at h.toSnapshot
    (readout_collision_on h.toSnapshot (j+1) hne) hd hε
  rw [sample_iff,Cycle.phase,eventually_curry_iff]
  filter_upwards [q.radial_pos,q.radial_zero.eventually_lt_const (half_pos hδ)] with r hr hu
  refine eventual_uniform q.main (S := fun a => (zone 0 r).sites a.2)
    (H := fun a l => dist (gain ν z c a j (if s then atom l else spot 0 a)
      (if t then atom l else spot 0 a)) (reading μ (j+1) 0 (image c)) < ε) ?_
  intro i hi
  obtain ⟨x,hx,ht⟩ := Layers.zone_compact q.main hr hi
  have hnear : ‖x‖ < δ := by
    change r < δ/2 at hu
    linarith only [hu,hδ,(Lower.zone_norm hr hx).2]
  have hm := (marked_close hnear j s).mirror (wall c)
  rw [List.map_replicate] at hm
  have hl := he (marked_packet ht j t) ((marked_packet ht j s).mirror (cluster_le q.main) (wall c))
    (marked_close hnear j t) hm
  simpa only [gain,Cloud.one,Cloud.value,wall,List.map_nil,List.nil_append,List.append_nil] using hl

theorem defect_limit_at (h : SelectedAt ν S z μ Γ q) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Tendsto (fun p => Vertical.defect ν z c p.1.2 j p.2) (sample q 0) (𝓝 0) := by
  have ht := ((gain_limit_at h hc j true true).sub
    ((gain_limit_at h hc j true false).const_mul 2)).add (gain_limit_at h hc j false false)
  rw [show ∀ x : ℝ, x - 2*x + x = 0 from fun _ => by ring] at ht
  exact ht

theorem gain_limit (h : Selected ν S z μ Δ q) (hc : 0 < c) (j : ℕ) (s t : Bool) :
    Tendsto (fun p => gain ν z c p.1.2 j
      (if s then atom p.2 else spot 0 p.1.2) (if t then atom p.2 else spot 0 p.1.2))
      (sample q Δ) (𝓝 (reading μ (j+1) 0 (image c))) :=
  gain_limit_at h.general hc j s t

theorem defect_limit (h : Selected ν S z μ Δ q) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Tendsto (fun p => Vertical.defect ν z c p.1.2 j p.2) (sample q Δ) (𝓝 0) :=
  defect_limit_at h.general hc j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift
