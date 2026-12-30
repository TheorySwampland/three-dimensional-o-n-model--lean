module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first puncture costs the product of the magnetic and source
scales. This price holds on every free volume enclosing the two
local weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Gap.Screen.Positive.Exterior (moved_box)
open Rigid.Special.Source.Insertion (point_bounded)
open Price (Paid)

variable {F : Frame} {B d : ℝ} {P : Pricing F.ν B} {f : Point 2 → ℝ}

theorem Ready.start (h : F.Ready P d) : F.Ready P (P.U * F.ρ) :=
  ⟨h.time,h.smooth,h.fine,le_rfl,by linarith only [h.small,h.room]⟩

theorem Ready.point_cover (h : F.Ready P d) (z : Site) :
    F.Covers (F.position z) (F.region z d) := by
  have he : 2*F.ρ ≤ 8*d := by linarith only [h.radius,h.room,h.smooth]
  exact fun w hw => moved_box z (Nat.ceil_mono (mul_le_mul_of_nonneg_right he
    (exp_pos _).le)) (F.covers_point h.large z w hw)

theorem Ready.paid_remove (h : F.Ready P d) (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z d) (F.site f)
      (F.point (F.position z) - F.mask d z f (shift z (F.point 0)))
      (1/F.ρ^3 * expense (2*F.ρ) * expense (8*d) * (P.L+P.C)) := by
  let X := F.point (F.position z)
  let g := F.removed d z f
  have hg := hf.removed F d z
  have hy : IsBoundedObservable (X * F.decrement g) :=
    (point_bounded h.smooth _).mul (decrement_bounded h.smooth hg.toCompactSource)
  have he := h.point_cover z
  have hk := covers_removed h.smooth h.large (h.radius.trans h.room) z f
  rw [point_at]
  apply Paid.symm
  rw [show F.mask d z f X - X = X * F.decrement g by
    rw [decrement_eq,mul_sub,mul_one]; rfl]
  apply Paid.direct hy (fun _ _ e => congrArg₂ (· * ·)
    (point_support h.smooth he e) (hk.decrement_support h.smooth hg.toCompactSource e))
  intro D hd
  have hρ := h.smooth
  have hv : 2*F.ρ ≤ 1 := by linarith only [h.radius,h.room,h.small,hρ]
  have ht := P.sensor.window rfl hρ hv h.large h.sensor_size hf (z := z)
    (D := D) (fun w hw => hd (he w hw))
  have hh := h.segment le_rfl le_rfl h.small
  have hu := P.field.window rfl hρ ⟨by linarith only [h.positive],h.small⟩
    (by linarith only [hh.large]) hh.local_size hf hg hk (hk.mono hd)
  refine ht.remove hu hy (by positivity) fun σ => ?_
  change |X σ * (exp (-F.field g σ)-1)| ≤
    1/F.ρ^3 * |F.ρ^3 * X σ| * |exp (-F.field g σ)-1|
  rw [abs_mul,abs_mul,abs_of_pos (pow_pos hρ 3)]
  exact le_of_eq (by field_simp)

theorem Ready.paid_seed (h : F.Ready P d) (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z d) (F.site f)
      (F.point (F.position z) - F.mask (P.U*F.ρ) z f (shift z (F.point 0)))
      (P.opening * d^(3/2:ℝ)) := by
  have hu : 0 < P.U := by linarith only [P.spin.size]
  have h₀ := h.smooth
  refine ((h.start.paid_remove hf z).extend (F.region_mono z h.room)).mono ?_
  have he : expense F.ρ * expense F.ρ / F.ρ^3 = F.ρ^(3/2:ℝ) := by
    unfold expense
    rw [← rpow_add h₀,← rpow_natCast,← rpow_sub h₀]
    norm_num
  have hs : expense (2*F.ρ) = expense 2 * expense F.ρ := mul_rpow (x := (2:ℝ)) (by norm_num) h₀.le
  have ht : expense (8*(P.U*F.ρ)) = expense (8*P.U)*expense F.ρ := by
    rw [← mul_assoc]
    exact mul_rpow (x := 8*P.U) (by positivity) h₀.le
  calc
    _ = P.opening * F.ρ^(3/2:ℝ) := by rw [hs,ht,← he]; unfold Pricing.opening; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow h₀.le (h.radius.trans h.room) (by norm_num)) P.opening_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
