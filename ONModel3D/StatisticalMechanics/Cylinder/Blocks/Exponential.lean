module

public import ONModel3D.StatisticalMechanics.Cylinder.Blocks.Quartic
import Mathlib.Tactic

/-! Fourth moments from a two-sided exponential bound at a single scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks

open Finset MeasureTheory Filter
open FixedCenter.Large (prismMap)
open FixedCenter.Large.Spectrum (step)
open QuantumFieldTheory.SpinField.Critical
open PhaseDiagram
open scoped InnerProductSpace Topology

def factor (β : ℝ) : ℝ := √(√(48 * Real.exp (1 / (2 * β))))

theorem factor_pos (β : ℝ) : 0 < factor β := by unfold factor; positivity

theorem factor_pow (β : ℝ) : factor β ^ 4 = 48 * Real.exp (1 / (2 * β)) := by
  rw [factor, show 4 = 2*2 by decide, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]

theorem quartic_exp (x : ℝ) :
    x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg _) 4
  rw [Even.pow_abs (by decide : Even 4)] at h
  norm_num [Nat.factorial] at h
  have h' : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos hx]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  linarith

theorem exponential {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] [CompactSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : Ω → ℝ} {β s : ℝ} (hf : Continuous f) (hs : 0 < s)
    (ha : (∫ σ, Real.exp (f σ / s) ∂μ) ≤ Real.exp (1 / (2 * β)))
    (hb : (∫ σ, Real.exp (-(f σ / s)) ∂μ) ≤ Real.exp (1 / (2 * β))) :
    lpNorm f 4 μ ≤ factor β * s := by
  have hp := factor_pos β
  have hi := (hf.div_const s).rexp.integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hj := (hf.div_const s).neg.rexp.integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  have hq : (∫ σ, (f σ / s) ^ 4 ∂μ) ≤ factor β ^ 4 := by
    refine (integral_mono
      (((hf.div_const s).pow 4).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hi.add hj).const_mul 24) (fun σ => quartic_exp (f σ / s))).trans ?_
    rw [integral_const_mul, integral_add' hi hj, factor_pow]
    simp only [Pi.neg_apply]
    linarith
  refine fourth_le hf (by positivity) ?_
  rw [mul_pow, ← div_le_iff₀ (by positivity : 0 < s^4), ← integral_div]
  simpa only [div_pow] using hq

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Blocks
end
