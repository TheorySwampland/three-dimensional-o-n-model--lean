module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Gram
public import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolute convergence and multiplication of finitely many series, with
one nonnegative integer summation variable per directed bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

namespace Current

variable {R : Type*} [NormedCommRing R] [CompleteSpace R]

theorem product_series (E : Type) [Fintype E] :
    ∀ (f : E → ℕ → R) (s : E → R), (∀ e, HasSum (f e) (s e)) →
      (∀ e, Summable fun n => ‖f e n‖) →
      HasSum (fun m : E → ℕ => ∏ e, f e (m e)) (∏ e, s e) ∧
      Summable (fun m : E → ℕ => ‖∏ e, f e (m e)‖) := by
  classical
  refine Fintype.induction_empty_option (P := fun E _ =>
    ∀ (f : E → ℕ → R) (s : E → R), (∀ e, HasSum (f e) (s e)) →
      (∀ e, Summable fun n => ‖f e n‖) →
      HasSum (fun m : E → ℕ => ∏ e, f e (m e)) (∏ e, s e) ∧
      Summable (fun m : E → ℕ => ‖∏ e, f e (m e)‖)) ?_ ?_ ?_ E
  · intro A B _ e ih f s hf hn
    let := Fintype.ofEquiv _ e.symm
    obtain ⟨hu,hv⟩ := ih (fun i => f (e i)) (fun i => s (e i))
      (fun i => hf (e i)) (fun i => hn (e i))
    let g := e.arrowCongr (Equiv.refl ℕ)
    have he (m : A → ℕ) : ∏ i, f i (g m i) = ∏ i, f (e i) (m i) := by
      rw [← e.prod_comp (fun i => f i (g m i))]
      simp [g]
    rw [← g.hasSum_iff,← g.summable_iff,← e.prod_comp s]
    simp only [Function.comp_def,he]
    exact ⟨hu,hv⟩
  · intro f s _ _
    constructor
    · simp
    · exact (hasSum_unique _).summable
  · intro A _ ih f s hf hn
    obtain ⟨hu,hv⟩ := ih (fun i => f (some i)) (fun i => s (some i))
      (fun i => hf (some i)) (fun i => hn (some i))
    let e : (Option A → ℕ) ≃ ℕ × (A → ℕ) := Equiv.piOptionEquivProd
    have ht := (hf none).mul hu (summable_mul_of_summable_norm (hn none) hv)
    have hh := (hn none).mul_norm hv
    rw [← e.symm.hasSum_iff,← e.symm.summable_iff]
    simp only [Function.comp_def,e,Fintype.prod_option,Equiv.piOptionEquivProd_symm_apply]
    exact ⟨ht,hh⟩

theorem expansion {E : Type} [Fintype E] [NormedAlgebra ℝ R] [NormedAlgebra ℚ R] (U : E → R) :
    HasSum (fun m : E → ℕ => ∏ e, ((m e).factorial : ℝ)⁻¹ • U e ^ m e)
      (NormedSpace.exp (∑ e, U e)) := by
  rw [NormedSpace.exp_sum]
  exact (product_series E _ _ (fun e => NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (U e))
    (fun e => NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) (U e))).1

end Current

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
