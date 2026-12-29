module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Turn.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Arc.Reading
public import UniqueCFT.Entropy.Loop.Corner.AllRay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pressure readings for the first wing of two convex equal-radius
shoulders. The straight extension is reflected to the horizontal ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Turn

open Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder

variable {r a b θ x : ℝ}

open UniqueCFT.Geometry

private theorem reading (S : Finset Sweep.Site → ℝ) (r : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hu : a+b ≤ 1/2) (w : ℂ) :
    TwoSided.pressure S (Quiet.Chord.joined r a r b) (turn r b w) =
      TwoSided.pressure S (left r (a+b)) w :=
  TwoSided.pressure_motion S (Circle.exp (-b)) (mirrorShift r (-b)) (region r ha hb hu) w

theorem arc (S : Finset Sweep.Site → ℝ) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hu : a+b ≤ 1/2) (hθ : θ ∈ Icc 0 a) :
    TwoSided.pressure S (Quiet.Chord.joined r a r b) (-point r a (rise r θ)) =
      Radial.Arc.p S r (a+b) (b+θ) := by
  have hp := Fillet.axis_angle_pi (β := a+b) ⟨add_pos ha hb,hu⟩
  rw [Radial.Arc.p,← reading S r ha hb hu]
  congr 1
  have ht : b+θ ∈ Icc 0 (a+b) :=
    ⟨add_nonneg hb.le hθ.1, by linarith only [hθ.2]⟩
  rw [point_rise hr.le hp ht,point_rise hr.le (by linarith only [hp,hb]) hθ]
  apply Complex.ext
  · rw [(coordinates _ _ _).1]
    simp only [Complex.neg_re,Complex.neg_im,asComplex,rise,sin_add,cos_add]
    linarith only [congrArg (fun u => u*(r*sin θ)) (sin_sq_add_cos_sq b)]
  rw [(coordinates _ _ _).2]
  simp only [Complex.neg_re,Complex.neg_im,asComplex,rise,sin_add,cos_add]
  linarith only [congrArg (fun u => u*(r*cos θ)) (sin_sq_add_cos_sq b)]

theorem ray {S : Finset Sweep.Site → ℝ} (hf : Inner.FlipInvariant S)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hu : a+b ≤ 1/2) (hx : 0 ≤ x) :
    TwoSided.pressure S (Quiet.Chord.joined r a r b)
      (-point r a (rise r a + x * sin a)) =
      TwoSided.pressure S (left r (a+b)) (x : ℂ) := by
  have hp := Fillet.axis_angle_pi (β := a+b) ⟨add_pos ha hb,hu⟩
  have hs : a ∈ Ioo 0 (π/2) := ⟨ha, Fillet.axis_angle_small ⟨ha,by linarith only [hu,hb]⟩⟩
  have he : -point r a (rise r a + x * sin a) = mirror r a (x:ℂ) := by
    rcases hx.eq_or_lt with hx | hx
    · rw [← hx,zero_mul,add_zero,point_rise hr.le (by linarith only [hp,hb]) ⟨ha.le,le_rfl⟩]
      apply Complex.ext <;> simp only [mirror_re,mirror_im,Complex.neg_re,Complex.neg_im,
        asComplex,rise,Complex.ofReal_re,Complex.ofReal_im] <;> ring
    rw [mul_comm x]
    exact Corner.side_mirror hs r hx
  rw [he,← mirror_pressure hf r ⟨add_pos ha hb,hp⟩ (x:ℂ),← reading S r ha hb hu]
  congr 1
  apply Complex.ext
  · rw [(coordinates _ _ _).1]
    simp only [mirror_re,mirror_im,Complex.ofReal_re,Complex.ofReal_im,sin_add,cos_add]
    linarith only [congrArg (fun u => u*(cos a*x + r*sin a)) (sin_sq_add_cos_sq b)]
  rw [(coordinates _ _ _).2]
  simp only [mirror_re,mirror_im,Complex.ofReal_re,Complex.ofReal_im,sin_add,cos_add]
  linarith only [congrArg (fun u => u*(r*cos a - sin a*x)) (sin_sq_add_cos_sq b)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed.Turn
end
