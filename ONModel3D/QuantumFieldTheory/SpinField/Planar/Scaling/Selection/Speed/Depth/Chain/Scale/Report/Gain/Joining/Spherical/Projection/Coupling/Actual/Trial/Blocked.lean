module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Election
import Mathlib.Tactic.Linarith

/-! If an antipode is blocked by several nested spheres, the largest
obstruction is unique and is not enclosed in any other sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar

open Spherical
open Spherical.Atlas (Space)
open Spherical.Mixed (Graph)
open Spherical.Mixed.Graph
open MeasureTheory Finset
open scoped Classical

variable {D B R : ℝ} {z : Space} {g u : Graph}
    {i j : Fin g.word.1}

def Blocked (D B : ℝ) (z : Space) (g : Graph) (i : Fin g.word.1) : Prop :=
  dist (g.point i) (-z) < (D/2)*g.finalScale B i

def Leading (D B : ℝ) (z : Space) (g : Graph) (i : Fin g.word.1) : Prop :=
  Blocked D B z g i ∧ ∀ j, Blocked D B z g j → g.finalScale B j ≤ g.finalScale B i

theorem exists_leading (h : ¬g.Clearance (D/2) B z) : ∃ i, Leading D B z g i := by
  unfold Clearance at h
  push Not at h
  let t := univ.filter (Blocked D B z g)
  have ht : t.Nonempty := by
    obtain ⟨i,hi⟩ := h
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image t (g.finalScale B) ht
  exact ⟨i,(mem_filter.mp hi).2,fun j hj => hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩

variable (hD : 2 ≤ D) (hB : 1 ≤ B) (hp : g.Protected D B)
include hD hB

theorem Leading.outer (h : Leading D B z g i) (j : Fin g.word.1) :
    ¬g.Enclosed D B i j := by
  intro he
  have hd := one_le_two.trans hD
  have hi := final_pos (g := g) hB i
  have hj := final_pos (g := g) hB j
  have h₀ := hole_le (g := g) hd hB j
  have h₁ := h.1
  unfold Blocked at h₁
  unfold Enclosed at he
  have h₂ : Blocked D B z g j := by
    unfold Blocked
    have h₃ := dist_triangle (g.point j) (g.point i) (-z)
    rw [dist_comm (g.point j) (g.point i)] at h₃
    linarith only [h₃,h₁,he,h₀,mul_le_mul_of_nonneg_right hD hj.le,
      mul_pos (one_pos.trans_le hd) hi]
  linarith only [h.2 j h₂,he,h₀,le_mul_of_one_le_left hi.le hd,
    dist_nonneg (x := g.point i) (y := g.point j)]

include hp in
theorem Leading.unique (h : Leading D B z g i) (h' : Leading D B z g j) : i = j := by
  by_contra hn
  rcases hp hn with hs|hs|hs
  · have hi := h.1
    have hj := h'.1
    unfold Blocked at hi hj
    unfold Separate at hs
    linarith only [dist_triangle_right (g.point i) (g.point j) (-z),
      hs,hi,hj,dist_nonneg (x := g.point i) (y := g.point j)]
  · exact h.outer hD hB j hs
  exact h'.outer hD hB i hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
