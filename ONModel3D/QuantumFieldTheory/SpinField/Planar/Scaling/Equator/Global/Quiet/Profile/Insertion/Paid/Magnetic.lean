module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Seed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At the last guard, the point has a projected price at the wall
scale. Its difference from the punctured bare spin has an additional
gain from the ratio of the smoothing width to that scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_sub)
open Rigid.Special.Source.Insertion (point_bounded)
open Price (Paid)

variable {F : Frame} {B d : ℝ} {P : Pricing F.ν B} {f : Point 2 → ℝ}

theorem Ready.paid_expand (h : F.Ready P d) (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z d) (F.site f)
      (F.mask (P.U*F.ρ) z f (shift z (F.point 0)) - F.mask d z f (shift z (F.point 0)))
      (P.crossing * d^(3/2:ℝ)) := by
  have hd := h.positive
  have hk := P.spin.positive
  have hr := h.smooth.trans_le h.radius
  refine (h.start.paid_change h.room h.small hf (point_bounded h.smooth 0) h.support z
    (p := 3/4) (Q := P.K * d^(-(3/4:ℝ))) (by constructor <;> norm_num) (by positivity)
    ?_).mono (le_of_eq ?_)
  · intro u hu
    have hu' := hr.trans_le hu.1
    refine (h.point hu).2.2.trans_eq ?_
    rw [div_rpow hd.le hu'.le,rpow_neg hu'.le,rpow_neg hd.le]
    have he := rpow_pos_of_pos hd (3/4:ℝ)
    field_simp
  have he : d^(-(3/4:ℝ)) * expense d = d^(3/2:ℝ) := by
    rw [expense,← rpow_add hd]
    norm_num
  rw [← he]
  unfold Pricing.crossing
  ring

theorem Ready.paid_opened (h : F.Ready P d) (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z d) (F.site f)
      (F.point (F.position z) - F.mask d z f (shift z (F.point 0)))
      ((P.opening + P.crossing) * d^(3/2:ℝ)) := by
  rw [add_mul]
  exact (h.paid_seed hf z).trans (h.paid_expand hf z)

theorem Ready.paid_magnetic (h : F.Ready P d) (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z d) (F.site f) (F.point (F.position z))
      (P.magnetic * d^(-(3/4:ℝ))) := by
  have hp := h.start.paid_terminal h.room h.small hf (point_bounded h.smooth 0) h.support z
  have hm := hp.mono (mul_le_mul_of_nonneg_left (h.point ⟨h.room,le_rfl⟩).2.2 P.wall.pos.le)
  have ht : d^(3/2:ℝ) ≤ d^(-(3/4:ℝ)) :=
    rpow_le_rpow_of_exponent_ge h.positive (by linarith only [h.small]) (by norm_num)
  have he := (h.paid_opened hf z).mono (mul_le_mul_of_nonneg_left ht
    (add_pos P.opening_pos P.crossing_pos).le)
  exact (he.apply hm).mono (le_of_eq (by unfold Pricing.magnetic; ring))

theorem Ready.paid_bare (h : F.Ready P d) (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z d) (F.site f) (F.point (F.position z) - F.mask d z f (shift z F.bare))
      (P.magnetic * (d^(3/2:ℝ) + F.ρ/d*d^(-(3/4:ℝ)))) := by
  have hx := point_bounded h.smooth 0
  have hp := h.start.paid_terminal h.room h.small hf (hx.sub F.bare_bounded)
    (fun _ _ e => congrArg₂ (· - ·) (h.support e) (F.bare_support _ e)) z
  rw [shift_sub,mask_sub] at hp
  have hm := hp.mono (mul_le_mul_of_nonneg_left (h.point ⟨h.room,le_rfl⟩).2.1 P.wall.pos.le)
  have h₁ := P.opening_pos
  have h₂ := P.crossing_pos
  have h₃ := P.wall.pos
  have h₄ := P.spin.positive
  have hd := h.positive
  have hρ := h.smooth
  refine ((h.paid_opened hf z).trans hm).mono ?_
  unfold Pricing.magnetic
  linarith only [show 0 ≤ P.A * P.K * d^(3/2:ℝ) by positivity,
    show 0 ≤ (P.opening+P.crossing) * (F.ρ/d*d^(-(3/4:ℝ))) by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
