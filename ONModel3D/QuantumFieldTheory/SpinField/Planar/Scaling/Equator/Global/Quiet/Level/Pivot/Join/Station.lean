module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Join.Sight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Join.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The first pivot is on the left shoulder and the second is on
the floor. Both terminal cross-sections return to the floor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join

open Set Real Biarc
open Tent (chip outer)
open scoped RealInnerProductSpace

namespace Data

variable {f k i j : Frame} {a b h L : ℝ} {Y : Set Space} (g : Data f k a b h L)
include g

theorem first (v : View f k a b h Y) (hi : Choice k i a 20 (0-1*(L/32)) L 1) :
    Station (patch f k a b L) i Y L (turn h L) (chip L) (h^2) a := by
  have hp := g.size.1
  have hh := near_of_choice hi g.same (g.tilt.trans (by linarith only [g.height.2,hp]))
    (g.tangent.trans (by linarith only [g.height.2,hp]))
  have ha := (component (i.base-f.base) 0).trans hh.base
  rw [g.base] at ha
  change |i.base 0-1| ≤ L/29 at ha
  refine ⟨by linarith only [(abs_le.mp ha).1,g.size.2],by linarith only [g.size.2],
    g.visible hh (near_self hi) ⟨le_rfl,by linarith only [g.size.2]⟩,g.sight hi g.same le_rfl v,
    ⟨by unfold chip; positivity,by unfold chip; linarith only [hp]⟩,g.roof_bound,g.curved,?_,?_⟩
  · intro y hy hd
    rw [hi.same]
    unfold chip at hd
    refine g.on_shoulder hy ((norm_sub_le_norm_sub_add_norm_sub _ i.base _).trans
      (by linarith only [hh.base,hd,hp])) ?_
    have hn := abs_real_inner_le_norm k.tangent (y-i.base)
    rw [inner_sub_right,k.norm_tangent,one_mul] at hn
    have ht := (abs_real_inner_le_norm (k.tangent-f.tangent) y).trans
      (mul_le_mul_of_nonneg_right g.tangent (norm_nonneg _))
    rw [inner_sub_left,hy,mul_one] at ht
    linarith only [(abs_le.mp ht).1,(abs_le.mp hn).2,(abs_le.mp hi.coordinate).2,
      hd,g.height.2,hp]
  intro y hy hd ht
  have hn := (abs_real_inner_le_norm (k.tangent-f.tangent) y).trans
    (mul_le_mul_of_nonneg_right g.tangent (norm_nonneg _))
  rw [inner_sub_left,hy,mul_one] at hn
  refine g.off hy (.inr ?_)
  have hl : ‖y-i.base‖ ≤ 1/10^20 := by linarith only [hd,g.size.2]
  linarith only [(abs_le.mp (hi.project y)).2,(abs_le.mp hn).2,ht,
    mul_le_mul_of_nonneg_left hl hp.le,g.height.2,hp]

theorem last (v : View f k a b h Y) (hj : Choice f j b 20 (0-(-1)*(L/32)) L (-1)) :
    Station (patch f k a b L) j Y (4*outer) (turn h L) (chip L) (h^2) b := by
  have hp := g.size.1
  have hs : L ≤ 4*outer := by unfold outer; linarith only [g.size.2]
  have hh := near_of_choice hj g.same.symm
    (by rw [norm_sub_rev]; linarith only [g.tilt,g.height.2,hp])
    (by rw [norm_sub_rev]; linarith only [g.tangent,g.height.2,hp])
  have ha := (component (j.base-f.base) 0).trans (near_self hj).base
  rw [g.base] at ha
  change |j.base 0-1| ≤ L/29 at ha
  refine ⟨by linarith only [(abs_le.mp ha).1,g.size.2],by norm_num [outer],
    g.visible (near_self hj) hh ⟨hs,by norm_num [outer]⟩,g.sight hj rfl hs v,
    ⟨by unfold chip; positivity,by unfold chip; linarith only [hp,hs]⟩,g.floor_bound,g.curved',?_,?_⟩
  · intro y hy hd
    rw [hj.same]
    unfold chip at hd
    have hi := abs_real_inner_le_norm f.tangent (y-j.base)
    rw [inner_sub_right,f.norm_tangent,one_mul] at hi
    exact g.off hy (.inr (by linarith only [(abs_le.mp hi).1,
      (abs_le.mp hj.coordinate).1,hd,hp]))
  intro y hy hd ht
  have hi := (abs_le.mp (hj.project y)).2
  refine g.off hy (.inl ?_)
  unfold outer at ht hd
  have hl : ‖y-j.base‖ ≤ 1/10^20 := by linarith only [hd]
  linarith only [hi,ht,mul_le_mul_of_nonneg_left hl hp.le,hp,g.size.2]

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join
end
