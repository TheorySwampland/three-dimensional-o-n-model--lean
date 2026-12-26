module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fourth moment controls the second power of the envelope
against a bounded event test by the square root of its probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation

open MeasureTheory Window
open scoped ENNReal

variable {m : ℕ} {β Δ : ℝ}

theorem bounded_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} (hf : Measurable f) (hp : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    MemLp f 2 μ := by
  refine (memLp_top_of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)).mono_exponent
    le_top
  rw [Real.norm_of_nonneg (hp x).1]
  exact (hp x).2

theorem square_bound (hβ : 0 < β) (hΔ : 0 < Δ) (hs : (m:ℝ)*Δ ≤ Buffer.threshold β)
    {f : Sample m → ℝ} (hf : Measurable f) (hp : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    Integrable (fun x => bound β x ^ 2 * f x) (law β m Δ) ∧
    (∫ x, bound β x ^ 2 * f x ∂law β m Δ) ≤
      √(Buffer.constant β) * √(∫ x, f x ∂law β m Δ) := by
  obtain ⟨hi,hc⟩ := Buffer.fourth hβ hΔ hs
  have h₁ : MemLp (fun x => bound β x ^ 2) 2 (law β m Δ) := by
    rw [memLp_two_iff_integrable_sq (f := fun x => bound β x ^ 2) ((Buffer.continuous_bound β).pow 2).aestronglyMeasurable]
    simpa only [← pow_mul] using hi
  have h₂ := bounded_memLp (μ := law β m Δ) hf hp
  refine ⟨h₁.integrable_mul h₂, ?_⟩
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := law β m Δ) (f := fun x => bound β x ^ 2)
    (g := f) Real.HolderConjugate.two_two (ae_of_all _ fun x => sq_nonneg _)
    (ae_of_all _ fun x => (hp x).1) (by simpa using h₁) (by simpa using h₂)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← pow_mul] at h
  refine h.trans (mul_le_mul (Real.sqrt_le_sqrt hc) (Real.sqrt_le_sqrt ?_)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  exact integral_mono ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp h₂)
    (h₂.integrable (by norm_num)) (fun x => by nlinarith only [(hp x).1,(hp x).2])

theorem bound_one (hβ : 0 < β) (x : Sample m) : 1 ≤ bound β x := by
  apply Real.one_le_exp_iff.mpr
  exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

theorem exp_le (hβ : 0 < β) (x : Sample m) (i : Arm) :
    Real.exp (2*‖x.1 i.2‖*‖Polar.last (x.2 i)‖) ≤ bound β x := by
  apply Real.exp_le_exp.mpr
  have h : 2 ≤ Real.exp 2 := by linarith only [Real.add_one_le_exp 2]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    (norm_nonneg _)).trans ((le_add_of_nonneg_left (show 0 ≤ 2*β*Real.cosh 1 by positivity)).trans ?_)
  exact add_le_add_right (Finset.single_le_sum (f := fun j : Arm => Real.exp 2 * ‖x.1 j.2‖ * ‖Polar.last (x.2 j)‖) (fun _ _ => by positivity) (Finset.mem_univ i)) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fluctuation
end
