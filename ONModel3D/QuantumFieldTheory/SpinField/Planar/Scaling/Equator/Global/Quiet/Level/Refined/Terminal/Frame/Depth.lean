module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Statement
import Mathlib.Tactic.Linarith

/-! The height discrepancy of the two supports is quadratic up to the opening angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal

open Set Metric Filter Real Biarc
open scoped RealInnerProductSpace Topology

variable {f k : Frame} {h H C l a b L : ℝ} {z x : ℂ} {y : Space} {F E : Set ℂ}

theorem Bend.tilt (g : Bend f k a b C h) (hc : 0 ≤ C*h) : ‖k.normal-f.normal‖ ≤ C*h := by
  rcases g.2 with t|t
  · rwa [t.1,sub_self,norm_zero]
  exact t.2.2

theorem Bend.gap (g : Bend f k a b C h) (ha : |a| ≤ 10) (hb : |b| ≤ 10)
    (hc : 0 ≤ C*h) (hy : ‖y‖ = 1) :
    |k.score a y - f.score b y| ≤ 10*‖y-f.base‖^2 + C*h*‖y-f.base‖ := by
  have hm := (abs_real_inner_le_norm (k.normal-f.normal) (y-f.base)).trans
    (mul_le_mul_of_nonneg_right (g.tilt hc) (norm_nonneg _))
  have he := k.nb
  rw [g.1] at he
  rw [inner_sub_left,inner_sub_right,inner_sub_right,he,f.nb,sub_zero,sub_zero] at hm
  have hi := mul_le_mul_of_nonneg_right ((abs_sub a b).trans (add_le_add ha hb)) (sq_nonneg ‖y-f.base‖)
  rw [k.score_chord a hy,f.score_chord b hy,g.1,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hm
  have hu : |(a-b)*‖y-f.base‖^2| ≤ (10+10)*‖y-f.base‖^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖y-f.base‖)]
    exact hi
  constructor <;> linarith only [abs_le.mp hu,h₁,h₂]

theorem Bend.meridian (g : Bend f k a b C h) (ha : |a| ≤ 10) (hb : |b| ≤ 10)
    (hc : 0 ≤ C*h) (hy : ‖y‖ = 1) (hx : ⟪f.tangent,y⟫ = 0)
    (hd : C*h < ‖y-f.base‖) (hu : ‖y-f.base‖ ≤ 1/100) :
    (0 < f.score b y → 0 < k.score a y) ∧ (f.score b y < 0 → k.score a y < 0) := by
  have hh := g.gap ha hb hc hy
  have hp := mul_le_mul_of_nonneg_right hd.le (norm_nonneg (y-f.base))
  have hn := f.on_meridian hy hu hx
  rw [chord f.norm_base hy] at hn
  have hr := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖y-f.base‖)
  have hr' : |b*‖y-f.base‖^2| ≤ 10*‖y-f.base‖^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg ‖y-f.base‖)]
    exact hr
  have hd' := sq_pos_of_pos (hc.trans_lt hd)
  rw [f.score_chord b hy] at hh ⊢
  rcases le_total 0 ⟪f.normal,y⟫ with h₁|h₁
  · rw [abs_of_nonneg h₁] at hn
    constructor <;> intro h₂ <;> linarith only [h₂,hn,abs_le.mp hr',hd',hp,abs_le.mp hh]
  rw [abs_of_nonpos h₁] at hn
  constructor <;> intro h₂ <;> linarith only [h₂,hn,abs_le.mp hr',hd',hp,abs_le.mp hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal
end
