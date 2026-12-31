module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Growth and separation of the two image intervals. The
buffer on either end only has to absorb the normal thickness. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost

open Set Real Metric
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane shadow develop above below)

variable {a c h r u t s w : ℝ} {x y z : ℂ}

open Corner.Thin (InBand)
variable {d b : ℝ} {A : Set ℂ}

def middle (c a : ℝ) := (axis (c+a)+axis (c-a))/2
def span (c a h : ℝ) := (axis (c+a)-axis (c-a))/2+8*h

structure Tight (c a : ℝ) : Prop where
  pos : 0 < a
  range : |c|+a ≤ 1/8

namespace Tight

variable (g : Tight c a)
include g

theorem left : c-a ∈ region := ⟨by linarith only [neg_le_abs c,g.range],
  by linarith only [le_abs_self c,g.range,g.pos]⟩

theorem right : c+a ∈ region := ⟨by linarith only [neg_le_abs c,g.range,g.pos],
  by linarith only [le_abs_self c,g.range]⟩

theorem contains (hz : |z.re-c| < a) : z.re ∈ region :=
  ⟨by linarith only [g.left.1,(abs_lt.mp hz).1],by linarith only [g.right.2,(abs_lt.mp hz).2]⟩

theorem projected : middle c a ∈ Icc (3/2:ℝ) (5/2) := by
  unfold middle
  exact ⟨by linarith only [(axis_bound g.left).1,(axis_bound g.right).1],
    by linarith only [(axis_bound g.left).2,(axis_bound g.right).2]⟩

theorem size (hh : 0 < h) : span c a h ∈ Ioc (0:ℝ) (4*a+8*h) := by
  have he := slope g.left g.right (by linarith only [g.pos])
  unfold span
  exact ⟨by linarith only [he.1,g.pos,hh],by linarith only [he.2]⟩

theorem maps (hy : InBand c a h A) : InBand (middle c a) (span c a h) (8*h) (turn '' A) := by
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨hr,hi⟩ := hy z hz
  have he := g.contains hr
  obtain ⟨hl,hu⟩ := abs_lt.mp hr
  obtain ⟨ht,hv⟩ := across he hi
  obtain ⟨hs,hw⟩ := abs_lt.mp ht
  refine ⟨abs_lt.mpr ?_,hv⟩
  unfold middle span
  exact ⟨by linarith only [hs,(slope g.left he (by linarith only [hl])).1,hl],
    by linarith only [hw,(slope he g.right (by linarith only [hu])).1,hu]⟩

theorem separated (g' : Tight d b) (he : a+b+16*h+s < |c-d|) (hs : 0 ≤ s) (hh : 0 < h) :
    span c a h + span d b h + s < |middle c a-middle d b| := by
  unfold span middle
  rcases lt_abs.mp he with h₁|h₂
  · have ht := (slope g'.right g.left (by linarith only [h₁,hh,hs])).1
    exact lt_abs.mpr (.inl (by linarith only [h₁,ht]))
  have ht := (slope g.right g'.left (by linarith only [h₂,hh,hs])).1
  exact lt_abs.mpr (.inr (by linarith only [h₂,ht]))

theorem avoids (ha : InBand c a h A) (z : ℂ) (hz : z ∈ closure A) : 2-(1:ℝ)*z ≠ 0 := by
  have he : closure A ⊆ {z : ℂ | z.re ≤ 1/8} :=
    closure_minimal (fun z hz => (g.contains (ha z hz).1).2)
      (isClosed_le Complex.continuous_re continuous_const)
  have hl : z.re ≤ 1/8 := he hz
  simp only [Complex.ofReal_one,one_mul,sub_ne_zero]
  intro hx
  rw [← hx,Complex.re_ofNat] at hl
  norm_num at hl

end Tight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost
end
