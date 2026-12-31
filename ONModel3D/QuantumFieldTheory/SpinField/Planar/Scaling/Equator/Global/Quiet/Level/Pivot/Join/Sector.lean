module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Join.Data
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the disagreement of the two circular supports the chord
is controlled by its tangent projection. This fixes the sign of
the displacement caused by a small tilt, even close to tangency. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join

open Set Real Biarc
open scoped RealInnerProductSpace

variable {f k : Frame} {a b h L : ℝ} {y : Space}

def mixed (f k : Frame) (a b : ℝ) (y : Space) :=
  (f.score b y ≤ 0 ∧ 0 ≤ k.score a y) ∨ (k.score a y ≤ 0 ∧ 0 ≤ f.score b y)

namespace Data

variable (g : Data f k a b h L)
include g

theorem projected (y : Space) :
    |⟪k.normal,y⟫-⟪f.normal,y⟫| ≤ h*‖y-f.base‖ := by
  have hh := abs_real_inner_le_norm (k.normal-f.normal) (y-f.base)
  have hi : ⟪k.normal,f.base⟫ = 0 := by rw [← g.same,k.nb]
  rw [inner_sub_left,inner_sub_right,inner_sub_right,f.nb,hi,sub_zero,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right g.tilt (norm_nonneg _))

theorem normal_bound (hy : ‖y‖ = 1) (hm : mixed f k a b y) :
    |⟪f.normal,y⟫| ≤ 5*‖y-f.base‖^2+h*‖y-f.base‖ := by
  have h₁ := (abs_le.mp g.roof.2)
  have h₂ := (abs_le.mp g.floor.2)
  have hi := abs_le.mp (g.projected y)
  have hp := mul_nonneg g.pos.le (norm_nonneg (y-f.base))
  have hb := sq_nonneg ‖y-f.base‖
  unfold mixed at hm
  rw [f.score_chord b hy,k.score_chord a hy,g.same] at hm
  rcases hm with ⟨hl,hr⟩|⟨hl,hr⟩ <;> apply abs_le.mpr <;> constructor <;>
    linarith only [hl,hr,hi.1,hi.2,hp,mul_le_mul_of_nonneg_right h₁.1 hb,
      mul_le_mul_of_nonneg_right h₁.2 hb,mul_le_mul_of_nonneg_right h₂.1 hb,
      mul_le_mul_of_nonneg_right h₂.2 hb]

theorem central (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ ≤ 1/100) (hm : mixed f k a b y) :
    ‖y-f.base‖ ≤ 3*|⟪f.tangent,y⟫| ∧ |⟪f.normal,y⟫| ≤ |⟪f.tangent,y⟫| := by
  have h₁ := g.normal_bound hy hm
  have hi := tangent_chord f hy (hd.trans (by norm_num))
  have hh := norm_nonneg (y-f.base)
  constructor <;> linarith only [hi,h₁,hh,mul_le_mul_of_nonneg_right hd hh,
    mul_le_mul_of_nonneg_right g.tiny hh]

theorem angular (hs : 0 < ⟪k.normal,f.tangent⟫) :
    |1-⟪k.normal,f.normal⟫| ≤ ⟪k.normal,f.tangent⟫ := by
  have hi := f.coordinates k.normal
  have he : ⟪f.base,k.normal⟫ = 0 := by rw [← g.same,k.bn]
  rw [he,k.nn,real_inner_comm k.normal f.normal,real_inner_comm k.normal f.tangent] at hi
  have hn := chord f.norm_normal k.norm_normal
  rw [real_inner_comm] at hn
  have hh : 0 ≤ ⟪k.normal,f.normal⟫ := by
    linarith only [hn,pow_le_pow_left₀ (norm_nonneg _) (g.tilt.trans g.tiny) 2]
  rw [← sq_le_sq₀ (abs_nonneg _) hs.le,sq_abs]
  linarith only [hi,mul_nonneg hh (show 0 ≤ 1-⟪k.normal,f.normal⟫ by
    linarith only [hn,sq_nonneg ‖k.normal-f.normal‖])]

theorem order (hy : ‖y‖ = 1) (hd : ‖y-f.base‖ ≤ 1/100) (hm : mixed f k a b y)
    (ht : ⟪f.tangent,y⟫ ≤ 0) : f.score b y ≤ k.score a y := by
  rcases g.shape with ⟨hk,hs⟩|⟨hk,hs⟩
  · rw [hk]
    exact Tent.score_order f hs hy
  have hi := f.coordinates k.normal
  have hf := f.coordinates y
  have he : ⟪k.normal,y⟫ =
      ⟪k.normal,f.normal⟫*⟪f.normal,y⟫ + ⟪k.normal,f.tangent⟫*⟪f.tangent,y⟫ := by
    have hj := f.coordinates (k.normal+y)
    have hb : ⟪f.base,k.normal⟫ = 0 := by rw [← g.same,k.bn]
    simp only [inner_add_left,inner_add_right,hb,real_inner_comm k.normal f.normal,
      real_inner_comm k.normal f.tangent,real_inner_comm k.normal y] at hj hi
    linarith only [hj,hi,hf]
  have hh := mul_le_mul (g.angular hs) (g.central hy hd hm).2 (abs_nonneg _) hs.le
  rw [← abs_mul,abs_of_nonpos ht] at hh
  rw [f.score_chord b hy,k.score_chord a hy,g.same,hk,he]
  linarith only [(abs_le.mp hh).1]

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot.Join
end
