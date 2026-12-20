module

public import ONModel3D.StatisticalMechanics.LeeYang.ProductIntegral
public import ONModel3D.StatisticalMechanics.LeeYang.Signal
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A common majorant and convergence for all initial mixed derivatives,
continuity/cone-source.md, lines 105–113. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open MeasureTheory Filter

variable {I : Type*} {N : ℕ+}

private theorem norm_factors_le [DecidableEq I] (a : Fin N) (i : I)
    (l : List (I × Fin N)) (z : Spin N) : ‖factors a i l z‖ ≤ 1 := by
  induction l with
  | nil => simp [factors]
  | cons p l ih =>
    by_cases h : p.1 = i
    · have hp : ‖phase a p.2‖ = 1 := by unfold phase; split <;> simp
      rw [factors, ite_eq_left h, norm_mul, norm_mul, hp, one_mul, Complex.norm_real]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        ((PiLp.norm_apply_le z.val p.2).trans_eq (norm_eq_of_mem_sphere z))).trans ih
    · rwa [factors, ite_eq_right h]

theorem initial_reads [Fintype I] (a : Fin N) {x : Axis I N → ℝ} (hx : x none = 1) :
    ∃ M : ℝ, Reads a x (initial I a) (fun σ => Complex.exp (signal a x σ)) M := by
  classical
  have hc (i : I) : Continuous (fun z : Spin N => source a i x z.val) :=
    (source a i x).continuous_of_finiteDimensional.comp continuous_subtypeVal
  refine ⟨∏ i : I, ∫ z : Spin N, Real.exp ‖source a i x z.val‖ ∂sphereLaw N,
    (continuous_signal a x).cexp, Finset.prod_nonneg fun i _ =>
      integral_nonneg fun _ => (Real.exp_pos _).le, fun l => ⟨?_, ?_⟩⟩
  · intro m
    rw [integral_mixed_initial a m l hx, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
      norm_integral_le_of_norm_le
        ((hc i).norm.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
        (Eventually.of_forall fun z => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_factors_le a i l z)).trans
      (norm_partialExp_le _ _ _)
  · simp_rw [integral_mixed_initial a _ l hx, mark_integral_prod]
    exact tendsto_finsetProd _ fun i _ =>
      tendsto_partial_integral (sphereLaw N) (continuous_factors a i l) (hc i) (slots i l)

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
