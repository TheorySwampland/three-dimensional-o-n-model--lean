module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Reading
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual heat and conjugate heat on plane readings. The
two special scales follow from the radial relation for a single label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray

open Equator.Peak.Wall.Width (output)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable (hh : Heats J l p)
include hh

theorem push_output (ha : 0 < a) (hw : 0 ≤ w) (x : H) :
    J.push (p w) (output J l p a x) =
      output J l p (a/(1+w*a)) (bend J l p (w*a) x) := by
  rw [output, output, bend_apply, push_dilate hh _ hw, Real.exp_log (by positivity),
    hh.push_add (by positivity) zero_le_one, push_dilate hh _ zero_le_one,
    Real.exp_log (by positivity), hh.push_add (by positivity) (by positivity),
    Heats.dilate_add, ← Real.log_mul (by positivity) (by positivity),
    show 2*(a/(1+w*a))*(1+w*a) = 2*a by field_simp,
    show 2*a*w + 1 = (1+w*a)*1+w*a by ring]

theorem reverse_output (ha : 0 < a) (ht : 0 ≤ t) (x : H) :
    output J l p a (reverse J l p t x) = output J l p (a/(1+t)) x := by
  rw [output, reverse_apply, hh.push_add zero_le_one ht,
    push_dilate hh _ (by positivity), Real.exp_neg, Real.exp_log (by positivity),
    inv_mul_cancel₀ (by positivity), Heats.dilate_add, ← sub_eq_add_neg,
    ← Real.log_div (by positivity) (by positivity), output, mul_div_assoc]

theorem heat_output (ha : 0 < a) (ht : 0 ≤ t) (x : H) :
    p t (output J l p a x) =
      output J l p (a+t) (radial J l p (a/(a+t)) x) := by
  have hr : a/(a+t) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have he := hh.propagate hr (show 0 < a+t by positivity) x
  rwa [div_mul_cancel₀ a (by positivity), show (a+t)*(1-a/(a+t)) = t by field_simp; ring] at he

/-- Moving the reduced-height label to the exterior point gives the other order
of conjugate heat and radial contraction. -/
theorem bend_shift (ha : 0 < a) (x : H) :
    p (a/2) (output J l p (a/4) (bend J l p 1 x)) =
      J.push (p (1/a)) (output J l p (3*a) (radial J l p (2/3) x)) := by
  rw [heat_output hh (by positivity) (by positivity), push_output hh (by positivity)
    (by positivity), show a/4+a/2=3*a/4 by ring, show a/4/(3*a/4)=1/3 by field_simp,
    show 1/a*(3*a)=3 by field_simp, show (1:ℝ)+3=4 by norm_num, bend_three hh]

/-- The reduced-height price is a norm in the initial plane. -/
theorem bend_norm (ha : 0 < a) (x : H) :
    ‖output J l p (a/4) (bend J l p 1 x)‖ =
      ‖J.push (p 1) (l (log (1/(2*a))) (output J l p (2*a) x))‖ := by
  have he : l (log (1/(2*a))) (output J l p (2*a) x) = output J l p 1 x := by
    rw [output, output, Heats.dilate_add, ← Real.log_mul (by positivity) (by positivity),
      show 1/(2*a)*(2*(2*a))=2*1 by field_simp]
  rw [he, push_output hh (by norm_num) (by norm_num), one_mul, output, output,
    (l _).norm_map, (l _).norm_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
