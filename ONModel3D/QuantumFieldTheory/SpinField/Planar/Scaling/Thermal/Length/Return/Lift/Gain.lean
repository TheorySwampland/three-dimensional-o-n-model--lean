module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Lift.Gain
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Gain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Select

/-! The marked atom lies in a shrinking zone. Both choices for
its replica have the same collision limit, first along the selected
mesh and then along the return of the zone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift

open Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open FirstZero.Orbit (Cycle stage stage_le cluster_le reading eventual_uniform)
open FirstZero.Orbit.Lift (marked_packet)
open Cloud (Stage spot atom Packet Close)
open Replica.Free (Dose)
open Collision.Lower (wall image zone)
open Collision.Vertical (gain marked_close)
open List (replicate)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {c : ℝ} {q : Cycle} {U : Tail}

theorem transfer_near_at (h : Snapshot ν S z μ U)
    {X Y : List (Point 2)} {c ε : ℝ} (hr : Readout U ν z X Y c) (hd : X.Disjoint Y)
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {A B : List (Point 2)} {P N : Stage → List Dose},
      Packet (stage U : Filter Stage) P A → Packet (stage U : Filter Stage) N B →
      Close δ A X → Close δ B Y →
        ∀ᶠ a in (stage U : Filter Stage), dist (Cloud.value (ν a.2) z P N a) c < ε := by
  have ht : 0 < ε/3 := by positivity
  obtain ⟨ρ,hρ,hgap⟩ := Cloud.close_gap hd
  obtain ⟨r,h₀,he⟩ := hr _ ht
  refine ⟨min ρ (r/2),lt_min hρ (half_pos h₀),?_⟩
  intro A B P N hp hn ha hb
  have hab : A.Disjoint B := by
    intro x hx hy
    have hh := hgap A B (ha.mono (min_le_left ..)) (hb.mono (min_le_left ..)) x hx x hy
    exact hρ.not_ge (hh.trans_eq (dist_self _))
  have hes : Estimate U ν z A B c (ε/3) := by
    refine ⟨r/2,half_pos h₀,fun p n hi hP hN => he p n hi ?_ ?_⟩
    · exact (hP.trans (ha.mono (min_le_right ..))).mono (add_halves r).le
    · exact (hN.trans (hb.mono (min_le_right ..))).mono (add_halves r).le
  filter_upwards [hes.transfer_on h hp hn (stage_le U) hab ht.le ht] with a hu
  rw [Real.dist_eq]
  exact hu.trans_lt (by linarith only [hε])

theorem gain_limit_at (h : SelectedAt ν S z μ Γ q) (hc : 0 < c) (j : ℕ) (s t : Bool) :
    Tendsto (fun p => gain (ν p.1.2.2) z c p.1.2 j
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
    (H := fun a l => dist (gain (ν a.2) z c a j (if s then atom l else spot 0 a)
      (if t then atom l else spot 0 a)) (reading μ (j+1) 0 (image c)) < ε) ?_
  intro i hi
  obtain ⟨x,hx,ht⟩ := FirstZero.Orbit.Layers.zone_compact q.main hr hi
  have hnear : ‖x‖ < δ := by
    change r < δ/2 at hu
    linarith only [hu,hδ,(Lower.zone_norm hr hx).2]
  have hm := (marked_close hnear j s).mirror (wall c)
  rw [List.map_replicate] at hm
  have hl := he (marked_packet ht j t) ((marked_packet ht j s).mirror (cluster_le q.main) (wall c))
    (marked_close hnear j t) hm
  simpa only [gain,Cloud.one,Cloud.value,wall,List.map_nil,List.nil_append,List.append_nil] using hl

theorem defect_limit_at (h : SelectedAt ν S z μ Γ q) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Tendsto (fun p => Vertical.defect (ν p.1.2.2) z c p.1.2 j p.2) (sample q 0) (𝓝 0) := by
  have ht := ((gain_limit_at h hc j true true).sub
    ((gain_limit_at h hc j true false).const_mul 2)).add (gain_limit_at h hc j false false)
  rw [show ∀ x : ℝ, x - 2*x + x = 0 from fun _ => by ring] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Lift
