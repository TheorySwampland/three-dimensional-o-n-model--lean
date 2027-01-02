module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Dome.Fit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Each local enlargement lies in the frame of its physical
normalization. All angular levels use one fixed base resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome

open Set Metric Real
open scoped Pointwise ComplexConjugate
open Exact (scale multiplier reach chart outer)

variable {p q u r w c R a b s t l : ℝ} {e z : ℂ} {k n N j : ℕ}
    {E F : Set ℂ}

local notation "e₀" => Fan.point (Fan.angle k N j)
local notation "w₀" => Fan.width k N
local notation "A" => ball (origin q l w₀ u t e₀) (radius l w₀ u t + u/256)

theorem Basis.frame (h : Basis p q u w₀ c l) (ht : t ∈ Ioo (1:ℝ) 2)
    (hk : 3*l ≤ k) : A ⊆ Sheet.frame k u N j := by
  intro y hy
  have he := Fan.unit (Fan.angle k N j)
  have hm := (Exact.room h.valid ht (h.toStrip.core.trans_le h.order) h.margin).2
  have hd := dist_triangle y (origin q l w₀ u t e₀) e₀
  refine ⟨ball_subset_ball hm (h.within ht he hy),mem_ball.mpr ?_⟩
  unfold Sheet.breadth
  linarith only [hd,mem_ball.mp hy,h.bounded ht,h.nearby ht he,h.narrowest,
    h.width,mul_le_mul_of_nonneg_right hk h.width.le]

theorem basis (h : Fan.Strip p q u) (hm : q ≤ 1-u/4) (hk : 0 < k)
    (hc : c ∈ Ioc (0:ℝ) (1/16)) (hl : 0 < l)
    (h₁ : 10000000 ≤ l*c) (h₂ : l*Fan.width k 0 ≤ 1/8) (hh : Fan.Height k N c u) :
    Basis p q u w₀ c l := by
  have hr := Fan.relative_mem N 0
  have ht := Fan.width_eq k (Nat.zero_le N)
  have he := Fan.positive hk N
  refine ⟨h,hm,?_,hh.low,hc.1,hl,?_,h₁⟩
  · linarith only [hh.high,mul_le_mul_of_nonneg_right hc.2 he.le,he]
  rw [ht,← mul_assoc]
  exact (mul_le_of_le_one_right (mul_pos hl (Fan.positive hk 0)).le hr.2).trans h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome
end
