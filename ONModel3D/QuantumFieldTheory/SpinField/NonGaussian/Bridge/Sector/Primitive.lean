module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Power
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrating the remaining squared radius of one vertex. Each current
contribution acquires precisely the inverse number of pairing choices after
the extra half-edge is put back. The integrable majorant is the original
unmodified current series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)

theorem integral_ratePower (q : I → ℝ) (k : I → ℕ) (a : I) :
    (∫ t in (0 : ℝ)..q a, ratePower (Function.update q a t) k) =
      ratePower q k * q a / ((k a : ℝ) + 1) := by
  let C := ∏ i ∈ Finset.univ.erase a, q i ^ k i
  have hu (t : ℝ) : ratePower (Function.update q a t) k = C * t ^ k a := by
    rw [ratePower,← Finset.prod_erase_mul _ _ (Finset.mem_univ a),Function.update_self]
    refine congrArg (· * t ^ k a) ?_
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have he : ratePower q k = C * q a ^ k a :=
    (Finset.prod_erase_mul Finset.univ (fun i => q i ^ k i) (Finset.mem_univ a)).symm
  simp_rw [hu]
  rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),
    sub_zero,he,pow_succ]
  ring

/-- Integral at a single active vertex, still with fixed arrow multiplicities. -/
theorem integral_term (q : I → ℝ) (p n : I → ℕ) (a : I) (m : Arrow E → ℕ) :
    (∫ t in (0 : ℝ)..q a, term g (Function.update q a t) p n m) =
      term g q p n m * q a / ((choices g n m a : ℝ) + 1) := by
  unfold term
  rw [intervalIntegral.integral_const_mul,integral_ratePower]
  ring

/-- Integrate one step before summing over the remaining current. -/
theorem hasSum_integral_term {q : I → ℝ} (hq : 0 ≤ q) (p n : I → ℕ) (a : I) :
    HasSum (fun m => term g q p n m * q a / ((choices g n m a : ℝ) + 1))
      (∫ t in (0 : ℝ)..q a, tagged g (Function.update q a t) p n) := by
  have ha : 0 ≤ q a := hq a
  have hu : Continuous (fun t => Function.update q a t) :=
    (continuous_update (A := fun _ : I => ℝ) a).comp (continuous_const.prodMk continuous_id)
  have hU (t : ℝ) (ht : t ∈ Set.Ioc 0 (q a)) :
      0 ≤ Function.update q a t ∧ Function.update q a t ≤ q := by
    constructor
    · intro i
      by_cases h : i = a
      · subst i
        rw [Function.update_self]
        exact ht.1.le
      · rw [Function.update_of_ne h]
        exact hq i
    · intro i
      by_cases h : i = a
      · subst i
        rw [Function.update_self]
        exact ht.2
      · rw [Function.update_of_ne h]
  simp_rw [← integral_term g q p n a,intervalIntegral.integral_of_le ha]
  refine hasSum_integral_of_dominated_convergence (fun m _ => term g q p n m)
    (fun m => ((continuous_term g p n m).comp hu).aestronglyMeasurable) ?_
    (Eventually.of_forall fun _ => (hasSum_term g hq p n).summable) (integrable_const _) ?_
  · intro m
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨hu₀,hu₁⟩ := hU t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (term_nonneg g hu₀ _ _ _)]
    exact term_mono g hu₀ hu₁ _ _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hasSum_term g (hU t ht).1 p n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector
end
