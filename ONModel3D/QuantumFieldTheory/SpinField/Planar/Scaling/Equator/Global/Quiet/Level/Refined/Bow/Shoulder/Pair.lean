module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Shoulder.Turn
import Mathlib.Tactic.Linarith

/-! Fit a pair of spherical frames at a common point and
orient the tangent to select the correct branch of their union. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder

open Set Real Biarc
open Terminal (sign)
open Tip (altitude bend)
open Latitude (widths)
open scoped RealInnerProductSpace

variable {r d u a v w : ℝ}

theorem near (hr : r ∈ widths) (e : Bool) (x : Space)
    (hh : ‖axis d u - axis a v‖ ≤ 1000000*w) (hw : 0 < w) :
    ‖normal e r a v x - normal e r d u x‖ ≤ 3000000*w := by
  have h₁ : |sign e 1| = 1 := by cases e <;> norm_num [Terminal.sign]
  have hp := Latitude.widths_sin hr
  rw [normal,normal,← smul_sub,sub_sub_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_div,h₁,abs_of_pos hp,one_div,inv_mul_le_iff₀ hp]
  linarith only [hh,mul_le_mul_of_nonneg_right (Tip.radius_bounds hr).1 hw.le,hw]

theorem frames (hr : r ∈ widths) (e : Bool) (x : Space) (hx : ‖x‖ = 1)
    (hp : altitude d u x = cos r) (hq : altitude a v x = cos r)
    (hh : ‖axis d u - axis a v‖ ≤ 1000000*w) (hw : 0 < w)
    (hu : w ≤ 1/1000000000000) :
    ∃ f g : Frame, f.base = x ∧
      Terminal.Bend f g (sign e (bend r)) (sign e (bend r)) 1000000000000 w ∧
      (∀ y, f.score (sign e (bend r)) y = sign e ((altitude d u y - cos r)/sin r)) ∧
      (∀ y, g.score (sign e (bend r)) y = sign e ((altitude a v y - cos r)/sin r)) ∧
      ∀ y : Space, ‖y‖ = 1 → ‖y-x‖ ≤ 1/100 →
        (0 < Terminal.profile f g (sign e (bend r)) (sign e (bend r)) y →
          0 < f.score (sign e (bend r)) y ∨ 0 < g.score (sign e (bend r)) y) ∧
        (Terminal.profile f g (sign e (bend r)) (sign e (bend r)) y < 0 →
          f.score (sign e (bend r)) y < 0 ∧ g.score (sign e (bend r)) y < 0) := by
  let g := frame hr e x hx hq 1 (by norm_num)
  let t := ⟪g.normal,skew (normal e r d u x) x⟫
  obtain ⟨k,hk,ht⟩ : ∃ k : ℝ, k^2 = 1 ∧ 0 ≤ k*t := by
    rcases le_total 0 t with he|he
    · exact ⟨1,by norm_num,by simpa using he⟩
    exact ⟨-1,by norm_num,by simpa using he⟩
  let f := frame hr e x hx hp k hk
  have hs : 0 ≤ ⟪g.normal,f.tangent⟫ := by
    rw [Frame.tangent,real_inner_smul_right]
    exact ht
  have hn : ‖g.normal-f.normal‖ ≤ 3000000*w := near hr e x hh hw
  have hb := Tip.right_bend hr
  have ha : |sign e (bend r)| ≤ 3 := by
    cases e <;> simp only [Terminal.sign,Bool.false_eq_true,ite_false,ite_true,abs_neg,abs_le] <;>
      constructor <;> linarith only [hb.1,hb.2]
  exact ⟨f,g,rfl,⟨rfl,.inr ⟨rfl,hs,by linarith only [hn,hw]⟩⟩,
    score hr e hx hp hk,score hr e hx hq (show (1:ℝ)^2 = 1 by norm_num),
    switched (f := f) (g := g) rfl hs (by linarith only [hn,hu]) ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Shoulder
end
