module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Patch.Scene
import Mathlib.Tactic.Linarith

/-! At either comparison point the actual scaled prefix is
exactly a disk in a neighborhood of radius w. The central observer
is disjoint from that neighborhood. -/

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

local notation "P" => (b • (A ∩ B))
local notation "S" => (b • A)
local notation "X" => (b • (B \ closure A))
local notation "Q" => Sweep.retained S e r d

namespace Scene

variable (h : Scene p q u α w r d t U V)
include h

theorem near (hz : z ∈ X) : dist z e ≤ 10*w := by
  obtain ⟨y,hy,rfl⟩ := hz
  have he := dist_triangle (b • y) (b • e) e
  rw [dist_smul₀,Real.norm_of_nonneg h.pos.le] at he
  have hb := slide (Fan.unit α) h.boost
  have ht : b ≤ 2 := by linarith only [h.boost.2,h.duration.2]
  linarith only [he,hb,h.short,h.toStep.pos,
    mul_le_mul_of_nonneg_left (h.toCut.near hy) h.pos.le,
    mul_le_mul_of_nonneg_right ht h.toStep.pos.le]

theorem close (ha : |σ| = 1) (hR : R ∈ Icc (1:ℝ) (1+d))
    (hz : b • z ∈ ball (R • x₀) w) : dist z x₀ < 2*w := by
  have hx := unit (Fan.unit α) h.radius ha
  have h₁ := slide hx hR
  have h₂ := slide hx h.boost
  have h₃ := dist_triangle_right (R • x₀) (b • x₀) x₀
  have h₄ := dist_triangle (b • z) (R • x₀) (b • x₀)
  rw [dist_smul₀,Real.norm_of_nonneg h.pos.le] at h₄
  linarith only [h₁,h₂,h₃,h₄,h.short,h.toStep.pos,mem_ball.mp hz,
    le_mul_of_one_le_left (show 0 ≤ dist z x₀ from dist_nonneg) h.boost.1]

theorem endpoint (ha : |σ| = 1) :
    ∃ R ∈ Icc (1:ℝ) (1+d), Sweep.Endpoint S X (R • x₀) w R := by
  let R := b * side p q α x₀
  have hR : R ∈ Icc (1:ℝ) (1+d) := h.scale (range h.order _ _)
  have ht : 0 < R := zero_lt_one.trans_le hR.1
  have hx := unit (Fan.unit α) h.radius ha
  have hy := on_ring (Fan.unit α) h.radius ha
  refine ⟨R,hR,?_,?_,?_,?_⟩
  · rw [dist_zero_right,norm_smul,hx,Real.norm_of_nonneg ht.le,mul_one]
  · linarith only [h.width,hR.1]
  · refine disjoint_left.mpr fun z hz hX => ?_
    linarith only [slide hx hR,h.near hX,h.choose.lower,h.short,h.toStep.pos,hy,
      mem_ball.mp hz,dist_triangle x₀ (R • x₀) e,dist_comm x₀ (R • x₀),
      dist_triangle_left (R • x₀) e z]
  have he (y : ℂ) : b • y ∈ S ∩ ball (R • x₀) w ↔
      b • y ∈ ball 0 R ∩ ball (R • x₀) w := by
    rw [mem_inter_iff,mem_inter_iff,smul_mem_smul_set_iff₀ h.pos.ne']
    by_cases hh : b • y ∈ ball (R • x₀) w
    · have hm := h.close ha hR hh
      have hv : y ∈ V := h.within (h.buffer (mem_closedBall.mpr (by
        linarith only [hm,hy,h.choose.upper,h.toStep.pos,dist_triangle y x₀ e])))
      rw [Fan.before,mem_inter_iff,and_iff_right hv,mem_ball_zero_iff,norm_smul,
        Real.norm_of_nonneg h.pos.le,region h.choose h.toStep.pos h.width hx hy hm h.order]
      unfold R
      rw [mul_lt_mul_iff_right₀ h.pos]
    simp only [hh,and_false]
  ext z
  simpa only [smul_inv_smul₀ h.pos.ne'] using he (b⁻¹ • z)

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Patch
end
