module

public import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.CondVar

/-! The finite martingale maximal bound used on the common interval
of small posterior increments, center-kernel/rigid.md, lines 85–90. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open MeasureTheory ProbabilityTheory Filter Finset

theorem maximal_sq {X : Type*} [m : MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ m} {f : ℕ → X → ℝ} (hf : Martingale f ℱ μ)
    (hi : ∀ n, MemLp (f n) 2 μ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    a^2 * μ.real {x | ∃ j ≤ n, a ≤ |f j x|} ≤ ∫ x, f n x ^ 2 ∂μ := by
  have hs : Submartingale (fun j => f j ^ 2) ℱ μ := by
    refine ⟨fun j => (hf.stronglyMeasurable j).pow 2, ?_, fun j => (hi j).integrable_sq⟩
    intro i j hij
    have hv : 0 ≤ᵐ[μ] Var[f j; μ | ℱ i] := condExp_nonneg (ae_of_all _ fun _ => sq_nonneg _)
    filter_upwards [hv, condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le i) (hi j),
      hf.condExp_ae_eq hij] with x hx he hj
    rw [he, Pi.sub_apply, Pi.pow_apply, hj] at hx
    exact sub_nonneg.mp hx
  have hn : 0 ≤ (fun j => f j ^ 2) := fun _ _ => sq_nonneg _
  have hu := maximal_ineq hs hn (ε := ⟨a^2, sq_nonneg _⟩) n
  have hb := hu.trans (ENNReal.ofReal_le_ofReal
    (setIntegral_le_integral (hs.integrable n) (ae_of_all _ (hn n))))
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (integral_nonneg (hn n))] at ht
  have he : {x | a^2 ≤ (range (n+1)).sup' nonempty_range_add_one (fun j => (f j ^ 2) x)} =
      {x | ∃ j ≤ n, a ≤ |f j x|} := by
    ext x
    simp only [Set.mem_ofPred_eq, le_sup'_iff, mem_range_succ_iff, Pi.pow_apply,
      sq_le_sq, abs_of_pos ha]
  rw [← he]
  exact ht

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
