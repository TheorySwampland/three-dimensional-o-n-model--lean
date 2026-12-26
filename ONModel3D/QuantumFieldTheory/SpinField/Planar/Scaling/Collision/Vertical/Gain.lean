module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical.Gain.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Select

/-! Replacing one leg by the marked site on either side preserves the
same pure-cluster limit. At a fixed radius the marked site limits to an
actual point of the zone, which is only required to be near the origin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter QFTInfra.Foundation
open Cloud (Stage cluster cluster_le spot atom Packet Close)
open Lower (wall image phase zone)
open List (replicate)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ c : ℝ} {b : ℕ → ℝ}

private theorem marked_packet {i : Stage → Site} {x : Point 2}
    (hi : Tendsto (fun a => point a.2 (i a)) (cluster : Filter Stage) (𝓝 x))
    (j : ℕ) (s : Bool) :
    Packet (cluster : Filter Stage)
      (fun a => (if s then atom (i a) else spot 0 a) :: replicate j (spot 0 a))
      ((if s then x else 0) :: replicate j 0) := by
  have hs := (Cloud.smooth_spot 0).mono cluster_le
  induction j with
  | zero =>
    cases s
    · exact hs.replicate 1
    · exact Cloud.packet_atom hi
  | succ j ih =>
    simpa only [List.cons_append,List.replicate_succ'] using ih.snoc hs

private theorem marked_close {x : Point 2} {δ : ℝ} (hx : ‖x‖ < δ) (j : ℕ) (s : Bool) :
    Close δ ((if s then x else 0) :: replicate j 0) (replicate (j+1) 0) := by
  have hδ := (norm_nonneg _).trans_lt hx
  rw [List.replicate_succ]
  refine List.Forall₂.cons ?_ (Close.refl hδ _)
  cases s <;> simp [hδ,hx]

theorem gain_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (hc : 0 < c) (j : ℕ) (s t : Bool) :
    Tendsto (fun p => gain ν z c p.1.2 j
      (if s then atom p.2 else spot 0 p.1.2) (if t then atom p.2 else spot 0 p.1.2))
      (sample Δ) (𝓝 (b (j+1) * powerKernel Δ 0 (image c) ^ (j+1))) := by
  have hne : 0 ≠ image c := by
    have ht : 0 < image c 0 := (mul_pos zero_lt_two hc).trans_eq (Lower.image_apply c).symm
    exact fun he => ht.ne (congrFun he 0)
  have hd : (replicate (j+1) 0).Disjoint (replicate (j+1) (image c)) := by
    intro x hx hy
    exact hne ((List.eq_of_mem_replicate hx).symm.trans (List.eq_of_mem_replicate hy))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := transfer_near h hg (Cloud.readout_collision h hb (j+1) hne) hd hε
  rw [sample_iff,phase,eventually_curry_iff]
  filter_upwards [Lower.radial_pos,Lower.radial_zero.eventually_lt_const (half_pos hδ)] with r hr hu
  refine Cloud.eventual_uniform (S := fun a => (zone Δ r).sites a.2)
    (H := fun a l => dist (gain ν z c a j (if s then atom l else spot 0 a)
      (if t then atom l else spot 0 a)) (b (j+1) * powerKernel Δ 0 (image c) ^ (j+1)) < ε) ?_
  intro i hi
  obtain ⟨x,hx,ht⟩ := Lower.zone_compact hr hi
  have hnear : ‖x‖ < δ := by
    change r < δ/2 at hu
    linarith only [hu,hδ,(Lower.zone_norm hr hx).2]
  have hm := (marked_close hnear j s).mirror (wall c)
  rw [List.map_replicate] at hm
  have hl := he (marked_packet ht j t) ((marked_packet ht j s).mirror cluster_le (wall c))
    (marked_close hnear j t) hm
  simpa only [gain,Cloud.one,Cloud.value,wall,List.map_nil,List.nil_append,List.append_nil] using hl

theorem defect_limit (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) {c : ℝ} (hc : 0 < c) (j : ℕ) :
    Tendsto (fun p => defect ν z c p.1.2 j p.2) (sample Δ) (𝓝 0) := by
  have ht := ((gain_limit h hg hb hc j true true).sub
    ((gain_limit h hg hb hc j true false).const_mul 2)).add (gain_limit h hg hb hc j false false)
  rw [show ∀ x : ℝ, x - 2*x + x = 0 from fun _ => by ring] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
