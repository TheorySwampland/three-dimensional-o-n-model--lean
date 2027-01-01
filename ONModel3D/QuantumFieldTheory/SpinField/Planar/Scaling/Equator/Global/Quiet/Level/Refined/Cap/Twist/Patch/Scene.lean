module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Side
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A comparison scene on a scaled angular step. Its old prefix
contains the swept lower disk throughout the chosen frame, and
both actual shoulder radii lie between one and one plus the duration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch

open Set Metric Real
open scoped Pointwise
variable {α p q u w r d t σ R : ℝ} {U V : Set ℂ} {z y : ℂ}

local notation "e" => Fan.point α
local notation "x₀" => point e r σ
local notation "A" => Fan.before p q α V
local notation "B" => Fan.after p q α w U
local notation "b" => (1+t)

structure Scene (p q u α w r d t : ℝ) (U V : Set ℂ) : Prop extends Fan.Panel p q u α w U V where
  width : w ≤ 1/10000
  choose : Selected (Fan.point α) w r
  short : 100000*d ≤ w
  time : t ∈ Icc (4*u) (d-4*u)

namespace Scene

variable (h : Scene p q u α w r d t U V)
include h

theorem duration : d ∈ Ioc (0:ℝ) 1 :=
  ⟨by linarith only [h.time.1,h.time.2,h.positive],by linarith only [h.short,h.width]⟩

theorem radius : r ∈ Ioc (0:ℝ) 1 :=
  ⟨by linarith only [h.choose.lower,h.toStep.pos],by linarith only [h.choose.upper,h.width]⟩

theorem boost : b ∈ Icc (1:ℝ) (1+d) :=
  ⟨by linarith only [h.time.1,h.positive],by linarith only [h.time.2,h.positive]⟩

theorem pos : 0 < b := zero_lt_one.trans_le h.boost.1

theorem lower : 1+(t-4*u) ≤ b*p := by
  have ht : b ≤ 2 := by linarith only [h.boost.2,h.duration.2]
  linarith only [mul_le_mul_of_nonneg_left h.inside h.pos.le,
    mul_le_mul_of_nonneg_right ht h.positive.le,h.positive]

theorem scale (ha : R ∈ Icc p q) : b*R ∈ Icc (1:ℝ) (1+d) :=
  ⟨by linarith only [h.lower,h.time.1,mul_le_mul_of_nonneg_left ha.1 h.pos.le],
    (mul_le_of_le_one_right h.pos.le (ha.2.trans h.outside)).trans h.boost.2⟩

theorem inverse (hy : dist (b • y) e ≤ r) : y ∈ U := by
  have he := dist_triangle (b • y) e (b • e)
  rw [dist_smul₀,Real.norm_of_nonneg h.pos.le,dist_comm e] at he
  have hb := slide (Fan.unit α) h.boost
  refine h.buffer (mem_closedBall.mpr ?_)
  linarith only [hy,he,hb,h.short,h.choose.upper,h.toStep.pos,
    le_mul_of_one_le_left (dist_nonneg (x := y) (y := e)) h.boost.1]

theorem reserve (hz : z ∈ ball e r) (hy : ‖z‖ < 1+(t-4*u)) : z ∈ b • A := by
  have hp : ‖b⁻¹ • z‖ < p := by
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr h.pos).le,inv_mul_lt_iff₀ h.pos]
    exact hy.trans_le h.lower
  refine ⟨b⁻¹ • z,⟨h.within (h.inverse ?_),Fan.inner _ _ _ (mem_ball_zero_iff.mpr hp)⟩,
    smul_inv_smul₀ h.pos.ne' _⟩
  rw [smul_inv_smul₀ h.pos.ne']
  exact (mem_ball.mp hz).le

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch
end
