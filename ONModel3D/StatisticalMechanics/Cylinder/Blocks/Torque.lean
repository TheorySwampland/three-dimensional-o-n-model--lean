module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Arithmetic
public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Spread
import Mathlib.Tactic

/-! Rotation of the extensive squared mean on one box, with exact cancellation of the global part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

variable {N : ℕ+} {X : Type} [AddCommGroup X] [Fintype X]

def mark (c : Fin N) (i : X) (σ : X → Spin N) : ℝ :=
  2 * ((σ i).val 0 * torusMean σ c - (σ i).val c * torusMean σ 0)

def torque (c : Fin N) (B : Finset X) (σ : X → Spin N) : ℝ :=
  ∑ i ∈ B, mark c i σ

omit [AddCommGroup X] in
theorem continuous_mark (c : Fin N) (i : X) : Continuous (mark c i) := by
  have ht := continuous_torusMean N X
  unfold mark
  fun_prop

omit [AddCommGroup X] in
theorem continuous_torque (c : Fin N) (B : Finset X) : Continuous (torque c B) :=
  continuous_finsetSum _ fun i _ => continuous_mark c i

omit [AddCommGroup X] in
theorem torque_eq (c : Fin N) (B : Finset X) (σ : X → Spin N) :
    torque c B σ = 2 * (spread 0 B σ * torusMean σ c - spread c B σ * torusMean σ 0) := by
  simp only [torque, mark, spread, ← mul_sum, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul]
  ring

theorem torque_univ (c : Fin N) : torque c (univ : Finset X) = 0 := by
  funext σ
  rw [torque_eq, spread_univ, spread_univ, zero_mul, zero_mul, sub_self, mul_zero, Pi.zero_apply]

theorem mul_four_le {x y : ℝ} (h : |y| ≤ 1) : (x*y)^4 ≤ x^4 := by
  have hy := pow_le_one₀ (n := 4) (abs_nonneg _) h
  rw [Even.pow_abs (by decide : Even 4)] at hy
  rw [mul_pow]
  exact mul_le_of_le_one_right (by positivity) hy

omit [AddCommGroup X] in
theorem torque_four (c : Fin N) (B : Finset X) (σ : X → Spin N) :
    torque c B σ ^ 4 ≤ 128 * (spread 0 B σ ^ 4 + spread c B σ ^ 4) := by
  have h (a : Fin N) : |torusMean σ a| ≤ 1 :=
    (PiLp.norm_apply_le (torusMean σ) a).trans (Typical.mean_bound σ)
  rw [torque_eq, mul_pow]
  have hh := sub_four (spread 0 B σ * torusMean σ c) (spread c B σ * torusMean σ 0)
  linarith only [hh, mul_four_le (x := spread 0 B σ) (h c),
    mul_four_le (x := spread c B σ) (h 0)]

open Cylinder.Periodic (T)

theorem torque_bound {β h : ℝ} {r k : ℕ} [NeZero r] {L : ℕ+}
    (hβ : 0 < β) (hr : 0 < r) (hL : Even L.val) (c : Fin N)
    (hk : 0 < k) (hl : k ≤ L.val) (i : T (r*L.val) L) :
    (∫ σ, torque c (box (prismMap (r*L.val) L.val) i k) σ ^ 4
      ∂Ghost.law N β (prismMap (r*L.val) L.val) h) ≤
        256 * (coefficient β r ^ 4 * k ^ 10) := by
  let p := prismMap (r*L.val) L.val
  let B := box p i k
  let μ := Ghost.law N β p h
  have ht := continuous_torque c B
  have h₁ := continuous_spread (0 : Fin N) B
  have h₂ := continuous_spread c B
  change (∫ σ, torque c B σ ^ 4 ∂μ) ≤ _
  refine (integral_mono (integrable_on μ (by fun_prop))
    (integrable_on μ (by fun_prop)) (fun σ => torque_four c B σ)).trans ?_
  rw [integral_const_mul, integral_add (integrable_on μ (by fun_prop)) (integrable_on μ (by fun_prop))]
  have hq (a : Fin N) : (∫ σ, spread a B σ ^ 4 ∂μ) ≤ coefficient β r ^ 4 * k ^ 10 :=
    spread_bound hβ hr hL 0 h a hk hl i
  linarith only [hq 0, hq c]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
