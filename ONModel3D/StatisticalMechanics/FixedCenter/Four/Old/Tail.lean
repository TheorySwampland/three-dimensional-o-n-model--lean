module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Old.Definition

/-! The exact terminal exponential moment bounds the unnormalized
mass of labels whose endpoint count exceeds the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical ENNReal

variable {N : ℕ+} {V E : Type} {m : ℕ} {s Δ β B K : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (i : Side E)

def tail (Δ K : ℝ) (ω : World N V E m) :=
  ∑' n, Likelihood.mass G Δ t n ω * (if K < (Arrow.total n i : ℝ) then 1 else 0)

theorem measurable_tail (m : ℕ) (Δ K : ℝ) : Measurable (tail (m := m) G t i Δ K) :=
  Measurable.tsum fun n => (Likelihood.measurable_mass G Δ t n).mul_const _

theorem tail_nonneg (hΔ : 0 < Δ) (K : ℝ) (ω : World N V E m) :
    0 ≤ tail G t i Δ K ω :=
  tsum_nonneg fun n => mul_nonneg (Likelihood.mass_nonneg G hΔ t n ω)
    (by split <;> norm_num)

theorem hasSum_tail (hΔ : 0 < Δ) (K : ℝ) (ω : World N V E m) :
    HasSum (fun n => Likelihood.mass G Δ t n ω *
      (if K < (Arrow.total n i : ℝ) then 1 else 0)) (tail G t i Δ K ω) := by
  refine (Summable.of_nonneg_of_le ?_ ?_ (Likelihood.hasSum_mass G hΔ t ω).summable).hasSum
  · intro n
    exact mul_nonneg (Likelihood.mass_nonneg G hΔ t n ω) (by split <;> norm_num)
  · intro n
    exact mul_le_of_le_one_right (Likelihood.mass_nonneg G hΔ t n ω) (by split <;> norm_num)

theorem tail_le (hΔ : 0 < Δ) (K : ℝ) (ω : World N V E m) :
    tail G t i Δ K ω ≤ Terminal.moment G t i Δ ω * Real.exp (-K) := by
  rw [Terminal.moment_eq G t i hΔ]
  refine hasSum_le (fun n => ?_) (hasSum_tail G t i hΔ K ω)
    ((Terminal.hasSum_moment G t i hΔ ω).mul_right (Real.exp (-K)))
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Likelihood.mass_nonneg G hΔ t n ω)
  split
  · rename_i hn
    exact Real.one_le_exp (by linarith only [hn])
  · exact (Real.exp_pos _).le

theorem tail_bound (h : Radial.Control G t m Δ i.1)
    (hm : (m:ℝ)*Δ ≤ Buffer.threshold G.β) (K : ℝ) :
    Integrable (tail G t i Δ K) (G.law m Δ) ∧
      (∫ ω, tail G t i Δ K ω ∂G.law m Δ) ≤ Tilted.mass G t * D G.β * Real.exp (-K) := by
  obtain ⟨hi, hu⟩ := Terminal.bound G t i h
  refine Buffer.comparison (measurable_tail G t i m Δ K) (tail_nonneg G t i h.size K)
    (tail_le G t i h.size K) (hi.mul_const _) ?_
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (hu.trans (mul_le_mul_of_nonneg_left
    ((window G.pos h.size hm).trans (upper_le G.pos)) (Tilted.mass_pos G t).le))
    (Real.exp_pos _).le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Old
end
