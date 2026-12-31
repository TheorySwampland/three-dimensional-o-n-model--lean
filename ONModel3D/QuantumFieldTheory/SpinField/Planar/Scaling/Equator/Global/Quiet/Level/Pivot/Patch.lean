module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Relay
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common lower circle and a raised patch clipped by two more
circles. Reversing the normal and handedness leaves each forward
corridor fixed and gives the opposite region of the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Real Biarc
open scoped RealInnerProductSpace

def opposite (f : Frame) : Frame where
  base := f.base
  normal := -f.normal
  hand := -f.hand
  bb := f.bb
  nn := by rw [inner_neg_left,inner_neg_right,neg_neg,f.nn]
  bn := by rw [inner_neg_right,f.bn,neg_zero]
  hh := by rw [neg_sq,f.hh]

theorem opposite_tangent (f : Frame) : (opposite f).tangent = f.tangent := by
  have hh : skew (-f.normal) f.base = -skew f.normal f.base := by
    apply space_ext <;> simp only [skew_zero,skew_one,skew_two,PiLp.neg_apply] <;> ring
  change (-f.hand) • skew (-f.normal) f.base = f.hand • skew f.normal f.base
  rw [hh,neg_smul,smul_neg,neg_neg]

variable {f k : Frame} {a b r s : ℝ} {p : Support}

theorem Relay.opposed_frames (h : Relay f k a b s) :
    Relay (opposite f) (opposite k) a b s :=
  ⟨h.chip,h.room,h.outer,h.size,h.offset,by rw [opposite_tangent,opposite_tangent]; exact h.opposed⟩

theorem Support.Visible.opposite (h : p.Visible f r) :
    p.reverse.Visible (Pivot.opposite f) r := by
  have hh : p.reverse.radial (Pivot.opposite f) = -p.radial f := by
    simp [radial,reverse,Pivot.opposite,inner_neg_left]
    ring
  refine ⟨h.scale,?_,by rw [hh,abs_neg]; exact h.bound,?_,?_,by rw [hh]; exact neg_ne_zero.mpr h.round⟩
  · change 1/2 ≤ ⟪-p.pole,-f.normal⟫
    rw [inner_neg_left,inner_neg_right,neg_neg]
    exact h.direction
  · rw [horizontal,opposite_tangent,reverse,inner_neg_left,abs_neg]
    exact h.tilt
  rw [score_reverse,abs_neg]
  exact h.offset

theorem reverse_based (a : ℝ) (f : Frame) :
    (Support.based f a).reverse = Support.based (opposite f) (-a) := by
  change Support.mk (-(f.normal+a • f.base)) (-a) = Support.mk (-f.normal+(-a) • f.base) (-a)
  rw [neg_smul,neg_add]

structure Patch where
  floor : Support
  roof : Support
  left : Support
  right : Support

namespace Patch

variable (p : Patch)

def below := p.floor.lower ∪ (p.roof.lower ∩ (p.left.lower ∩ p.right.lower))
def above := p.floor.reverse.lower ∩
  (p.roof.reverse.lower ∪ (p.left.reverse.lower ∪ p.right.reverse.lower))

theorem below_open : IsOpen p.below :=
  p.floor.opened.union (p.roof.opened.inter (p.left.opened.inter p.right.opened))

theorem above_open : IsOpen p.above :=
  p.floor.reverse.opened.inter
    (p.roof.reverse.opened.union (p.left.reverse.opened.union p.right.reverse.opened))

theorem disjoint : Disjoint p.below p.above := by
  refine disjoint_left.mpr fun y hy hz => ?_
  rcases hy with hh|hh
  · exact disjoint_left.mp p.floor.disjoint hh hz.1
  rcases hz.2 with h|h|h
  · exact disjoint_left.mp p.roof.disjoint hh.1 h
  · exact disjoint_left.mp p.left.disjoint hh.2.1 h
  exact disjoint_left.mp p.right.disjoint hh.2.2 h

def plain (f : Frame) : Fin 4 → Curve :=
  ![p.floor.curve f,p.roof.curve f,p.left.curve f,p.right.curve f]

def inverted (f : Frame) : Fin 4 → Curve :=
  ![p.floor.reverse.curve (opposite f),p.roof.reverse.curve (opposite f),
    p.left.reverse.curve (opposite f),p.right.reverse.curve (opposite f)]

structure Visible (f : Frame) (r : ℝ) : Prop where
  floor : p.floor.Visible f r
  roof : p.roof.Visible f r
  left : p.left.Visible f r
  right : p.right.Visible f r

variable {p} (h : p.Visible f r)
include h

theorem Visible.good : ∀ i, (p.plain f i).Good r := by
  intro i
  fin_cases i
  · exact h.floor.good
  · exact h.roof.good
  · exact h.left.good
  exact h.right.good

theorem Visible.good_inverted : ∀ i, (p.inverted f i).Good r := by
  intro i
  fin_cases i
  · exact h.floor.opposite.good
  · exact h.roof.opposite.good
  · exact h.left.opposite.good
  exact h.right.opposite.good

theorem Visible.direct : Curve.Pattern (p.plain f) (chart f ⁻¹' p.below) := by
  rw [below,preimage_union,preimage_inter,preimage_inter,h.floor.lower,h.roof.lower,
    h.left.lower,h.right.lower]
  exact .sup (.leaf 0) (.inf (.leaf 1) (.inf (.leaf 2) (.leaf 3)))

theorem Visible.inverse : Curve.Pattern (p.inverted f) (chart (opposite f) ⁻¹' p.above) := by
  rw [above,preimage_inter,preimage_union,preimage_union,h.floor.opposite.lower,
    h.roof.opposite.lower,h.left.opposite.lower,h.right.opposite.lower]
  exact .inf (.leaf 0) (.sup (.leaf 1) (.sup (.leaf 2) (.leaf 3)))

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
