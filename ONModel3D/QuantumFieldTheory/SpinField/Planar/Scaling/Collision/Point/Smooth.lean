module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Definition

/-! At fixed splitting width the quadratic cutoff occupies a vanishing
fraction of the window as the width shrinks. Reflection preserves this
bound exactly and adds at most one mesh unit to the location error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Replica.Free (Dose mirrorDose_support)
open NonGaussian.Harmonic.Spatial (point unit_zero)
open Collision.Ring (Wall)
open scoped Topology

theorem smooth_spot (x : Point 2) : Smooth fine (spot x) x where
  prob := Eventually.of_forall fun a => cube_prob a.2 x a.1
  located := by
    intro ε hε
    rw [fine,eventually_curry_iff]
    have ht : ∀ᶠ r : ℝ in 𝓝[>] 0, r < ε/2 :=
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hε))
    filter_upwards [self_mem_nhdsWithin,ht] with r hr hsmall
    filter_upwards [Ring.cube_near (show 0 < r from hr)] with n hn i hi
    rw [spot,cube_support] at hi
    exact (hn x i hi).trans_lt (by linarith only [hsmall])
  small := by
    rw [fine,eventually_curry_iff]
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 0 < r at hr
    filter_upwards [cube_small hr (sq_pos_of_pos hr)] with n hn y
    refine (hn x y).trans_eq ?_
    field_simp

variable {L L' : Filter Stage} {v : Stage → Dose} {x : Point 2}

theorem Located.mono (h : Located L v x) (hl : L' ≤ L) : Located L' v x :=
  fun ε hε => (h ε hε).filter_mono hl

theorem Smooth.mono (h : Smooth L v x) (hl : L' ≤ L) : Smooth L' v x where
  prob := h.prob.filter_mono hl
  located := h.located.mono hl
  small := h.small.filter_mono hl

theorem Located.reflect (h : Located L v x) (hl : L ≤ fine) (w : Wall) :
    Located L (Cloud.reflect w v) (w.mirror x) := by
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (w.continuous_mirror.continuousAt (x := x))
    (ε/2) (half_pos hε)
  filter_upwards [h δ hδ,(unit_zero (mesh_limit.mono_left hl)).eventually_lt_const
    (half_pos hε)] with a hloc hu i hi
  rw [Cloud.reflect,mirrorDose_support] at hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
  refine (dist_triangle _ (w.mirror (point a.2 j)) _).trans_lt ?_
  exact (add_lt_add ((w.dist_mirror a.2 j).trans_lt hu) (hd (hloc j hj))).trans_eq
    (add_halves _)

theorem Smooth.reflect (h : Smooth L v x) (hl : L ≤ fine) (w : Wall) :
    Smooth L (Cloud.reflect w v) (w.mirror x) where
  prob := h.prob.mono fun _ ha => ha.mirror _ _
  located := h.located.reflect hl w
  small := by
    filter_upwards [h.small] with a ha y
    have he (i : Site) :
        dist (point a.2 (w.flip a.2 i)) (point a.2 y) =
          dist (point a.2 i) (point a.2 (w.flip a.2 y)) := by
      rw [← w.dist_flip a.2 i (w.flip a.2 y),w.flip_flip]
    rw [Cloud.reflect,sum_mirrorDose]
    exact (ha (w.flip a.2 y)).trans' (le_of_eq (congrArg (sum (v a)) (funext fun i => by
      rw [← he i]
      rfl)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
