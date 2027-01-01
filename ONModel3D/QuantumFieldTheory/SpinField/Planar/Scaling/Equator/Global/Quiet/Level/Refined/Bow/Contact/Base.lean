module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Contact.Space
import Mathlib.Tactic.Linarith

/-! The endpoint circles can coincide at a half turn.
Otherwise they are separated by the transverse displacement of
either endpoint from the middle diameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact

open Set Metric Real
open Latitude (widths)
open Bow.Fan (Data post size offset unit)
open scoped Classical

def capMark (θ d r v : ℝ) : Mark := (post θ d v r,Fan.size θ d r)

def base (θ d r b u : ℝ) : ListOfCircles :=
  {capMark θ d r (b-u),capMark θ d r (b+u),capMark θ d r b}

variable {θ d r b u β w l : ℝ}

theorem good (hr : Data θ d r) (v : ℝ) : Good (capMark θ d r v) := by
  simp only [capMark,Good,hr.norm]
  exact ⟨by linarith only [hr.offset_bounds.2],by linarith only [hr.range.1],
    by linarith only [hr.range.2]⟩

namespace Panel

theorem endpoint (p : Panel θ d u β w l) (hr : r ∈ widths) (b : ℝ) :
    Split w (capMark θ d r (b-u)) (capMark θ d r (b+u)) := by
  rcases p.sector with hu|rfl
  · apply Split.by_center
    refine le_trans ?_ (across_bound _ _ b)
    simp only [capMark,post,Fan.across_ray,add_sub_cancel_left,
      show b-u-b = -u by ring,sin_neg]
    have he := p.transverse hr hu
    exact (show w^3 ≤ -(offset θ d r * -sin u - offset θ d r * sin u) by
      linarith only [he,pow_pos p.pos 3]).trans (neg_le_abs _)
  left
  simp only [capMark,post,Fan.unit,cos_add_pi,cos_sub_pi,sin_add_pi,sin_sub_pi]

theorem midpoint (p : Panel θ d u β w l) (hr : r ∈ widths) (b : ℝ) :
    Split w (capMark θ d r (b-u)) (capMark θ d r b) ∧
    Split w (capMark θ d r (b+u)) (capMark θ d r b) := by
  have he := p.shift hr
  have hw := pow_pos p.pos 3
  constructor <;> apply Split.by_center <;> refine le_trans ?_ (along_bound _ _ b)
  · simp only [capMark,post,Fan.along_ray,sub_self,cos_zero,mul_one,
      show b-u-b = -u by ring,cos_neg]
    exact (show w^3 ≤ -(offset θ d r * cos u - offset θ d r) by
      linarith only [he,hw]).trans (neg_le_abs _)
  simp only [capMark,post,Fan.along_ray,sub_self,cos_zero,mul_one,add_sub_cancel_left]
  exact (show w^3 ≤ -(offset θ d r * cos u - offset θ d r) by
    linarith only [he,hw]).trans (neg_le_abs _)

theorem base_set (p : Panel θ d u β w l) (hr : r ∈ widths) (b : ℝ) :
    Basis w 3 (base θ d r b u) := by
  have h := p.scene.view hr
  have hm := p.midpoint hr b
  have hh := (Basis.one (w := w) (good h b)).add (good h (b+u))
    (by simpa using hm.2)
  refine hh.add (good h (b-u)) ?_
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro i (rfl|rfl)
  · exact p.endpoint hr b
  exact hm.1

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Contact
end
