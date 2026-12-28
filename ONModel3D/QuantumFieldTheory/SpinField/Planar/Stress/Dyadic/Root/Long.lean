module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Short

/-! Enlarging the diameter test at a fixed root in the larger table
creates terms only on injective tuples spanning a long edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open scoped Classical

variable {I : Type} [Fintype I] {T : Grid.Table I} {L M : ℝ}

namespace Trim

theorem long_le (ν : Grid.Law) (p : Part) (hT : T.pos T.root = 0)
    (hM : 1 ≤ M) (hle : L ≤ M) (y : I × Fin 2 → ℝ) (n : ℕ) :
    |Grid.chain ν M p T y n - Grid.chain ν L p T y n| ≤
      4096 * M ^ 3 * Chain.longCost T ν y L n := by
  have hp : 0 ≤ M := zero_le_one.trans hM
  rw [Grid.chain,Grid.chain,← mul_sub,← Finset.sum_sub_distrib,
    abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n.factorial : ℝ)⁻¹),
    Chain.longCost,mul_left_comm (4096 * M ^ 3),Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have hm : Grid.Included T L n i → Grid.Included T M n i :=
    fun h => ⟨h.1,h.2.1,fun j k => (h.2.2 j k).trans hle⟩
  by_cases h : Grid.Included T L n i
  · have hn : ¬ (Function.Injective i ∧ ¬Chain.close T L n i) := fun e => e.2 h.2.2
    rw [ite_eq_left h,ite_eq_left (hm h),ite_eq_right hn,sub_self,abs_zero,mul_zero]
  rw [ite_eq_right h,sub_zero]
  by_cases hi : Grid.Included T M n i
  · have he : Function.Injective i ∧ ¬Chain.close T L n i :=
      ⟨hi.2.1,fun hc => h ⟨hi.1,hi.2.1,hc⟩⟩
    rw [ite_eq_left hi,ite_eq_left he,Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun b _ => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (weight_le p hT hM hi b) (abs_nonneg _)
  rw [ite_eq_right hi,abs_zero]
  split <;> positivity

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
