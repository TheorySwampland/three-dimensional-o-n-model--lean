module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Join.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! At distance L/32 from the contact, both views need an angular
displacement proportional to h squared divided by L. The roof and
floor widths are taken from the actual central observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join

open Set Real Biarc
open Tent (chip outer)
open scoped RealInnerProductSpace

namespace Data

variable {f k i j : Frame} {a b h L e r c d : ℝ} {Y : Set Space} (g : Data f k a b h L)
include g

theorem left_form : (Tent.left f 0 L).Form f L (-20) := by
  apply Support.tilted_form _ (by norm_num) (by norm_num)
  rw [abs_le]
  constructor <;> linarith only [g.size.1]

theorem right_form : (right f).Form f L (-20) := by
  apply Support.tilted_form _ (by norm_num) (by norm_num)
  rw [abs_zero]
  linarith only [g.size.1]

theorem visible (hi : Near f i L e) (hj : Near k i L e) (hr : r ∈ Icc L (1/10^22)) :
    (patch f k a b L).Visible i r :=
  ⟨hi.visible (Support.based_form f g.floor_bound g.size.1.le) hr g.floor.1,
    hj.visible (Support.based_form k g.roof_bound g.size.1.le) hr g.roof.1,
    hi.visible g.left_form hr (by norm_num),hi.visible g.right_form hr (by norm_num)⟩

theorem upright : (patch f k a b L).Upright := by
  have hl : L ≤ 1 := g.size.2.trans (by norm_num)
  have hf : ‖f.normal-triple 0 1 0‖ ≤ 1/100 := by rw [g.normal,sub_self,norm_zero]; norm_num
  have hk : ‖k.normal-triple 0 1 0‖ ≤ 1/100 := by
    rw [← g.normal]
    exact (g.tilt.trans g.tiny).trans (by norm_num)
  exact ⟨(Support.based_form f g.floor_bound g.size.1.le).upright hl hf,
    (Support.based_form k g.roof_bound g.size.1.le).upright hl hk,
    g.left_form.upright hl hf,g.right_form.upright hl hf⟩

theorem sight (hi : Choice j i c d (0-e*(L/32)) L e)
    (hb : j.base = f.base) (hr : L ≤ r) (v : View f k a b h Y) :
    Sight i (patch f k a b L).floor (patch f k a b L).roof Y r (turn h L) (chip L) (h^2) := by
  have hp := g.size.1
  have hh := g.pos
  have he (y : Space) (hy : y ∈ Y) : ‖y-i.base‖ < L/29 ∧ L/36 ≤ ⟪i.tangent,y⟫ := by
    apply Tent.near_pivot hi
    rw [center,zero_smul,add_zero,hb]
    linarith only [v.near y hy,g.height.2,hp]
  have hm (y : Space) : ⟪i.tangent,y⟫ ≤ ‖y-i.base‖ := by
    have hu := (le_abs_self _).trans (abs_real_inner_le_norm i.tangent (y-i.base))
    rwa [inner_sub_right,i.tb,sub_zero,i.norm_tangent,one_mul] at hu
  refine ⟨by positivity,?_,by unfold turn; positivity,?_,?_,?_,?_,v.floor,v.roof⟩
  · linarith only [hr,hp,g.height.2,mul_le_mul_of_nonneg_right g.tiny hh.le]
  · intro y hy
    linarith only [(he y hy).1,hr,hp]
  · intro y hy
    unfold chip
    linarith only [(he y hy).2,hm y,hp]
  · intro y hy
    linarith only [(he y hy).1,(he y hy).2,hp]
  intro y hy
  rw [turn,div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left ((he y hy).2.trans (hm y)) (sq_nonneg h),
    mul_nonneg (sq_nonneg h) hp.le]

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join
end
