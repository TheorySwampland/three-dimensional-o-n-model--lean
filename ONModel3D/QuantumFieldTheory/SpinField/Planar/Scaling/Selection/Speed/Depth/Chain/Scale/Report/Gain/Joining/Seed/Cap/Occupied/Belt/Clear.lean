module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Election
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose an unobstructed point on the equator of a protected graph. An outer hole cannot contain a largest obstruction, and all its smaller interior holes miss the chosen point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Finset Network Spherical
open Spherical.Mixed (Graph)
open scoped Classical

variable {g : Graph} {D B : ℝ}

def hit (g : Graph) (D B : ℝ) :=
  Finset.univ.filter fun i => dist (g.point i) (-(turn 0)) < D*g.finalScale B i

theorem hit_iff {i : Fin g.word.1} :
    i ∈ hit g D B ↔ dist (g.point i) (-(turn 0)) < D*g.finalScale B i := by
  simp [hit]

set_option maxHeartbeats 760000 in
theorem clear (h : g.Protected D B) (hD : 2 ≤ D) (hB : 1 ≤ B)
    (hs : ∀ i, D * g.finalScale B i ≤ 1) :
    ∃ t : ℝ, ∀ i, D/2 * g.finalScale B i < dist (g.point i) (-(turn t)) := by
  have hd := one_le_two.trans hD
  have hd' := zero_lt_one.trans_le hd
  by_cases hu : (hit g D B).Nonempty
  · obtain ⟨i,hi,hmax⟩ := exists_max_image (hit g D B) (g.finalScale B) hu
    have hi' := hit_iff.mp hi
    obtain ⟨t,h₁,h₂⟩ := escape _ (hs i) hi'
    refine ⟨t,fun j => ?_⟩
    have hp := g.final_pos hB i
    have hq := g.final_pos hB j
    by_cases e : i = j
    · subst j
      linarith only [h₁,mul_pos hd' hp]
    rcases h e with ha|ha|ha
    · unfold Graph.Separate at ha
      have ht := dist_triangle_right (g.point i) (g.point j) (-(turn t))
      linarith only [ha,ht,h₂,mul_pos hd' hq]
    · unfold Graph.Enclosed at ha
      have hh := g.hole_le hd hB j
      have hj : j ∈ hit g D B := by
        have ht := dist_triangle (g.point j) (g.point i) (-(turn 0))
        rw [dist_comm (g.point j) (g.point i)] at ht
        apply hit_iff.mpr
        linarith only [ha,hh,ht,hi',le_mul_of_one_le_left hq.le hd]
      linarith only [ha,hh,hmax j hj,le_mul_of_one_le_left hp.le hd,
        dist_nonneg (x := g.point i) (y := g.point j)]
    unfold Graph.Enclosed at ha
    rw [dist_comm (g.point j) (g.point i)] at ha
    have ht := dist_triangle (g.point i) (g.point j) (-(turn t))
    linarith only [h₁,ha,ht,g.hole_le hd hB i,mul_le_mul_of_nonneg_right hD hp.le,
      hp,mul_pos hd' hq]
  refine ⟨0,fun i => ?_⟩
  have he := le_of_not_gt (fun h' => hu ⟨i,hit_iff.mpr h'⟩)
  linarith only [he,mul_pos hd' (g.final_pos hB i)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
