module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Deformation.Linear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two masks differing by at most a constant times their
scale have vanishing cost even for a scalar of degree three.
The first-order term leaves a quarter power of that scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame Pricing PositiveSource expense)
open Equator.Quiet.Profile.Price (Hole Paid)
open Stress.Fixed Decay
open scoped Topology

variable {F : Frame} {B r K Q : ℝ} {P : Pricing F.ν B}
    {q : Hole} {f : Point 2 → ℝ} {a b : Mask}

def price (A C K Q r : ℝ) :=
  A * (Q / (r/128)^3) * (expense (8*(8*r))^2 * C) * 2 +
    3*(K*r)*(A * (Q / (r/128)^3) * (expense (8*(8*r)) * C))

theorem estimate (h : F.Fits q (r/8)) (hr : F.Ready P (8*r))
    (hf : PositiveSource f B) (ha : Shape r a) (hb : Shape r b)
    (hk : 0 < K) (hc : ∀ x, |a x - b x| ≤ K*r)
    (hq : q.charge ≤ Q/(r/128)^3) :
    Paid (F.region q.x (8*r)) (F.site f) (masked F a q.x f q.value - masked F b q.x f q.value)
      (price P.A P.C K Q r) := by
  have hu := ha.pos
  have hh := first_error h (by positivity) (by linarith only [hu]) hr hf ha hb
    (mul_pos hk hu) hc
  have hm := (error h hr hf ha).sub (error h hr hf hb)
  convert (hm.add hh).mono (N := price P.A P.C K Q r) ?_ using 1
  · abel
  have hC := P.field.positive
  have hx := mul_le_mul_of_nonneg_left hq P.wall.pos.le
  rw [price,← mul_two]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hx (by positivity)) (by norm_num))
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hx (by unfold expense; positivity)) (by positivity))

theorem price_zero (A C K Q : ℝ) :
    Tendsto (price A C K Q) (𝓝[>] 0) (𝓝 0) := by
  let D := (64:ℝ)^(9/4:ℝ)
  have hm (a p : ℝ) (hp : 0 < p) : Tendsto (fun r : ℝ => a*r^p) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_rpow hp.ne',mul_zero] using (he.rpow_const (.inr hp.le)).const_mul a
  have he := (hm (A*Q*128^3*D^2*C*2) (3/2) (by norm_num)).add
    (hm (3*K*A*Q*128^3*D*C) (1/4) (by norm_num))
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have h₁ : expense (8*(8*r)) = D*r^(9/4:ℝ) := by
    rw [expense,← mul_assoc,Real.mul_rpow (by norm_num) hr.le]
    norm_num [D]
  have h₂ : r^(9/4:ℝ) = r^(1/4:ℝ)*r^2 := by
    rw [← Real.rpow_natCast,← Real.rpow_add hr]
    norm_num
  have h₃ : r^(3/2:ℝ) = (r^(1/4:ℝ))^2*r := by
    rw [← Real.rpow_mul_natCast hr.le,← Real.rpow_add_one hr.ne']
    norm_num
  rw [price,h₁,h₂,h₃]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Deformation
end
