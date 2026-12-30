module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A magnetic point is paid at the final wall in the full
positive field. Its replacement by a bare spin under the punctured
source has a strictly smaller error when both radii shrink. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open NonGaussian MeasureTheory Real Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_sub)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}

def Pricing.magnetic (P : Pricing ν B) := P.opening + P.crossing + P.A * P.K

theorem Pricing.magnetic_pos (P : Pricing ν B) : 0 < P.magnetic :=
  add_pos (add_pos P.opening_pos P.crossing_pos) (mul_pos P.wall.pos P.spin.positive)

namespace Frame

variable {F : Frame} {P : Pricing F.ν B} {M d : ℝ} {z : Site} {f : Point 2 → ℝ}
    {H X Y : Observable}

theorem through_sub (hρ : 0 < F.ρ) (hf : PositiveSource f B) (z : Site) (d : ℝ)
    (hh : IsBoundedObservable H) (hx : IsBoundedObservable X) (hy : IsBoundedObservable Y) :
    F.through z f (X-Y) H d = F.through z f X H d - F.through z f Y H d := by
  rw [through,shift_sub,sub_mul]
  exact read_sub hρ (hf.blank F d z).toCompactSource
    ((hx.translate z).mul hh) ((hy.translate z).mul hh)

theorem Ready.opened (h : F.Ready P d) (hf : PositiveSource f B) (ho : F.Clear d z H M) :
    |F.mean f (F.point (F.position z) * H) - F.through z f (F.point 0) H d| ≤
      (P.opening + P.crossing) * M * d^(3/2:ℝ) := by
  rw [add_mul,add_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add (h.open_hole hf ho) (h.expand hf ho))

theorem Ready.magnetic (h : F.Ready P d) (hf : PositiveSource f B) (ho : F.Clear d z H M) :
    |F.mean f (F.point (F.position z) * H)| ≤ P.magnetic * M * d^(-(3/4:ℝ)) := by
  have hd := h.positive
  have hp := h.corridor.terminal P.free P.wall hf (point_bounded h.smooth 0) h.support ho
  have hm := hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.point ⟨h.room,le_rfl⟩).2.2 P.wall.pos.le) ho.nonneg)
  have ht : d^(3/2:ℝ) ≤ d^(-(3/4:ℝ)) :=
    rpow_le_rpow_of_exponent_ge hd (by linarith only [h.small]) (by norm_num)
  have he := (h.opened hf ho).trans (mul_le_mul_of_nonneg_left ht
    (mul_nonneg (add_pos P.opening_pos P.crossing_pos).le ho.nonneg))
  have ha := abs_sub_le (F.mean f (F.point (F.position z) * H)) (F.through z f (F.point 0) H d) 0
  rw [sub_zero,sub_zero] at ha
  unfold Pricing.magnetic
  linarith only [he,hm,ha]

theorem Ready.bare_error (h : F.Ready P d) (hf : PositiveSource f B) (ho : F.Clear d z H M) :
    |F.mean f (F.point (F.position z) * H) - F.through z f F.bare H d| ≤
      P.magnetic * M * (d^(3/2:ℝ) + F.ρ/d*d^(-(3/4:ℝ))) := by
  have hx := point_bounded h.smooth 0
  have hp := h.corridor.terminal P.free P.wall hf (hx.sub F.bare_bounded)
    (fun _ _ e => congrArg₂ (· - ·) (h.support e) (F.bare_support _ e)) ho
  rw [through_sub h.smooth hf z d ho.bounded hx F.bare_bounded] at hp
  have hm := hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.point ⟨h.room,le_rfl⟩).2.1 P.wall.pos.le) ho.nonneg)
  have ha := ((abs_sub_le _ _ _).trans (add_le_add (h.opened hf ho) hm))
  have h₁ := P.opening_pos
  have h₂ := P.crossing_pos
  have h₃ := P.wall.pos
  have h₄ := P.spin.positive
  have hd := h.positive
  have hρ := h.smooth
  have hM := ho.nonneg
  refine ha.trans ?_
  unfold Pricing.magnetic
  linarith only [show 0 ≤ P.A * P.K * M * d^(3/2:ℝ) by positivity,
    show 0 ≤ (P.opening+P.crossing) * M * (F.ρ/d*d^(-(3/4:ℝ))) by positivity]

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
