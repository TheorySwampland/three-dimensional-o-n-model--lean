module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Control
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first hole and all subsequent enlargements together cost at
most the three-halves power of the final radius, with no factor for
the number of scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion

open NonGaussian MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}

def Pricing.opening (P : Pricing ν B) := expense 2 * expense (8*P.U) * (P.L+P.C)

def Pricing.crossing (P : Pricing ν B) := Frame.transferCost P.A P.C (3/4) * P.K

theorem Pricing.opening_pos (P : Pricing ν B) : 0 < P.opening := by
  have hL := P.sensor.positive
  have hC := P.field.positive
  have hu : 0 < P.U := by linarith only [P.spin.size]
  unfold opening expense
  positivity

theorem Pricing.crossing_pos (P : Pricing ν B) : 0 < P.crossing :=
  mul_pos (Frame.transferCost_pos P.wall.pos P.field.positive (by norm_num)) P.spin.positive

namespace Frame

variable {F : Frame} {P : Pricing F.ν B} {M d : ℝ} {z : Site} {f : Point 2 → ℝ} {H : Observable}

theorem Ready.open_hole (h : F.Ready P d) (hf : PositiveSource f B) (ho : F.Clear d z H M) :
    |F.mean f (F.point (F.position z) * H) - F.through z f (F.point 0) H (P.U*F.ρ)| ≤
      P.opening * M * d^(3/2:ℝ) := by
  have hg := h.corridor
  have hu : 0 < P.U := by linarith only [P.spin.size]
  have h₀ := h.smooth
  refine (point_remove P.free h.smooth h.large h.radius (by linarith only [hg.stop,hg.order])
    P.field hg.local_size P.sensor h.sensor_size hf ho).trans ?_
  have he : expense F.ρ * expense F.ρ / F.ρ^3 = F.ρ^(3/2:ℝ) := by
    unfold expense
    rw [← rpow_add h₀,← rpow_natCast,← rpow_sub h₀]
    norm_num
  have hs : expense (2*F.ρ) = expense 2 * expense F.ρ := mul_rpow (x := (2:ℝ)) (by norm_num) h₀.le
  have ht : expense (8*(P.U*F.ρ)) = expense (8*P.U)*expense F.ρ := by
    rw [← mul_assoc]
    exact mul_rpow (x := 8*P.U) (by positivity) h₀.le
  calc
    _ = P.opening * M * F.ρ^(3/2:ℝ) := by rw [hs,ht,← he]; unfold Pricing.opening; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow h₀.le (h.radius.trans h.room) (by norm_num))
      (mul_nonneg P.opening_pos.le ho.nonneg)

theorem Ready.expand (h : F.Ready P d) (hf : PositiveSource f B) (ho : F.Clear d z H M) :
    |F.through z f (F.point 0) H (P.U*F.ρ) - F.through z f (F.point 0) H d| ≤
      P.crossing * M * d^(3/2:ℝ) := by
  have hd := h.positive
  have hk := P.spin.positive
  have hr := h.smooth.trans_le h.radius
  refine (h.corridor.change P.free P.field P.wall hf (point_bounded h.smooth 0) h.support ho
    (p := 3/4) (Q := P.K * d^(-(3/4:ℝ))) (by constructor <;> norm_num) (by positivity)
    ?_).trans_eq ?_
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

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion
end
