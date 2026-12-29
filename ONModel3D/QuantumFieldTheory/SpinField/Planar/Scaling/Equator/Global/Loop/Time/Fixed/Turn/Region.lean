module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Join
public import UniqueCFT.Entropy.Loop.ForceReflection
public import UniqueCFT.Entropy.Loop.Fillet.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rotate the joined equal-radius shoulders about their common center.
The supporting directions on the two original sides fill one interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Turn

open Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder

variable {r a b θ x : ℝ}

open UniqueCFT.Geometry

/-- Rotation by the second angle about the circle center. -/
def turn (r b : ℝ) (w : ℂ) : ℂ :=
  rotation (Circle.exp (-b)) w + mirrorShift r (-b)

theorem coordinates (r b : ℝ) (w : ℂ) :
    (turn r b w).re = cos b*w.re + sin b*(w.im+r) ∧
    (turn r b w).im = -sin b*w.re + cos b*(w.im+r) - r := by
  rw [turn,rotation_apply,Circle.coe_exp,Complex.exp_mul_I,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [mirrorShift,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,cos_neg,sin_neg]
  constructor <;> ring

theorem support_turn (r b θ : ℝ) (w : ℂ) :
    support r θ (turn r b w) = support r (θ+b) w := by
  rw [support,support,(coordinates r b w).1,(coordinates r b w).2,sin_add,cos_add]
  ring

theorem joined_test (r : ℝ) (ha : a ∈ Ioo 0 π) (hb : b ∈ Ioo 0 π) (w : ℂ) :
    w ∈ Quiet.Chord.joined r a r b ↔ ∀ θ ∈ Icc (-b) a, support r θ w < r := by
  let v : ℂ := ⟨-w.re,w.im⟩
  have hv (θ : ℝ) : support r θ v = support r (-θ) w := by
    simp only [support,v,sin_neg,cos_neg]
    ring
  have hj : w ∈ Quiet.Chord.joined r a r b ↔ w ∈ left r a ∧ v ∈ left r b := by
    change (_ ∧ w.re < abscissa r b (-w.im)) ↔ _ ∧ (w.im < 0 ∧ _ < -w.re)
    exact ⟨fun h => ⟨h.1,h.1.1,neg_lt_neg h.2⟩,fun h => ⟨h.1,neg_lt_neg_iff.mp h.2.2⟩⟩
  rw [hj,mem_left_iff_support _ _ ha,mem_left_iff_support _ _ hb]
  constructor
  · rintro ⟨h₁,h₂⟩ θ hθ
    rcases le_total 0 θ with ht | ht
    · exact h₁ _ ⟨ht,hθ.2⟩
    have ht' := h₂ (-θ) ⟨neg_nonneg.mpr ht,neg_le.mpr hθ.1⟩
    rwa [hv,neg_neg] at ht'
  intro h
  refine ⟨fun θ hθ => h _ ⟨(neg_nonpos.mpr hb.1.le).trans hθ.1,hθ.2⟩,?_⟩
  intro θ hθ
  rw [hv]
  exact h _ ⟨neg_le_neg hθ.2,(neg_nonpos.mpr hθ.1).trans ha.1.le⟩

theorem region (r : ℝ) (ha : 0 < a) (hb : 0 < b) (hu : a+b ≤ 1/2)
    (w : ℂ) : turn r b w ∈ Quiet.Chord.joined r a r b ↔ w ∈ left r (a+b) := by
  have hp := Fillet.axis_angle_pi (β := a+b) ⟨add_pos ha hb,hu⟩
  rw [joined_test r ⟨ha,by linarith only [hp,hb]⟩ ⟨hb,by linarith only [hp,ha]⟩,
    mem_left_iff_support r w ⟨add_pos ha hb,hp⟩]
  constructor
  · intro h θ hθ
    have ht := h (θ-b) ⟨by linarith only [hθ.1],by linarith only [hθ.2]⟩
    rwa [support_turn,sub_add_cancel] at ht
  intro h θ hθ
  rw [support_turn]
  exact h _ ⟨by linarith only [hθ.1,hb],by linarith only [hθ.2,hb]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Turn
end
