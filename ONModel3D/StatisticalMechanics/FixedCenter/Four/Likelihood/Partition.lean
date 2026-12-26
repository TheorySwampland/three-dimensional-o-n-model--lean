module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Bump

/-! A tangent to the exponential converts the termwise bound into an
ordinary partition estimate. The terminal exponential moment controls
the quadratic error, even when some individual terms vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

variable {i : Side E} {k k' : Side E → ℝ} {c c' : Side E × Fin m → ℝ}

theorem tangent (hd : 0 ≤ d) {x y z f a : ℝ} (hx : 0 ≤ x)
    (hxy : x ≤ Real.exp (f*d) * y) (hz : f*x ≤ a*z) :
    (1+a*3*d)*x - (a*d)*z ≤ Real.exp (a*3*d)*y := by
  have h := mul_le_mul_of_nonneg_left hxy (Real.exp_pos ((a*3-f)*d)).le
  rw [← mul_assoc, ← Real.exp_add, show (a*3-f)*d + f*d = a*3*d by ring] at h
  have hl := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp ((a*3-f)*d)) hx).trans h
  linarith only [hl, mul_le_mul_of_nonneg_right hz hd]

variable [Fintype E]

theorem Close.tangent_le (h : Close Δ d i k k' c c') (u v : E → V) (hC : 0 ≤ C)
    (n : Flow (Side E)) :
    (1+cap C*3*d)*Chain.normal u v k c 0 n -
      (cap C*d)*Chain.normal u v (bump k i (speed C)) c 0 n ≤
      Real.exp (cap C*3*d)*Chain.normal u v k' c' 0 n := by
  have hn := Chain.normal_nonneg u v h.hk h.hc 0 n
  refine tangent h.distance hn (h.normal_le u v 0 n) ?_
  rw [normal_bump, mul_left_comm (cap C), mul_comm (fee _)]
  exact mul_le_mul_of_nonneg_left (fee_cap hC (Nat.cast_nonneg _)) hn

variable [Fintype V]

theorem Close.partition_le (h : Close Δ d i k k' c c') (u v : E → V)
    (hC : 0 ≤ C) (hi : k i ≤ 2*C) :
    Chain.partition u v k c 0 ≤ Real.exp (cap C*3*d) * Chain.partition u v k' c' 0 := by
  have hx := Chain.hasSum_normal u v k c 0
  have hy := Chain.hasSum_normal u v k' c' 0
  have hz := Chain.hasSum_normal u v (bump k i (speed C)) c 0
  have hl := hasSum_le (h.tangent_le u v hC)
    ((hx.mul_left (1+cap C*3*d)).sub (hz.mul_left (cap C*d))) (hy.mul_left (Real.exp (cap C*3*d)))
  have hu := mul_le_mul_of_nonneg_left (partition_bump u v hC h.hk hi h.hc)
    (mul_nonneg (cap_nonneg C) h.distance)
  linarith only [hu, hl]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
