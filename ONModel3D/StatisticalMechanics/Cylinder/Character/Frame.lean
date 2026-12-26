module

public import ONModel3D.StatisticalMechanics.Cylinder.Character.Haar
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-! Trace on a space of linear maps, in coordinates of the two
underlying spaces. The component formula uses no topology on
the algebraic space of maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem trace_coords (b : Module.Basis ι ℂ V) (A : Module.End ℂ V) :
    LinearMap.trace ℂ _ A = ∑ i, b.coord i (A (b i)) := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => LinearMap.toMatrix_apply b b A i i

def column (b : Module.Basis ι ℂ V) (i : ι) : W →ₗ[ℂ] V →ₗ[ℂ] W where
  toFun y := (b.coord i).smulRight y
  map_add' _ _ := LinearMap.ext fun _ => smul_add _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => smul_comm _ _ _

omit [Fintype ι] in
theorem column_apply (b : Module.Basis ι ℂ V) (i : ι) (y : W) (x : V) :
    column b i y x = b.coord i x • y := rfl

theorem columns (b : Module.Basis ι ℂ V) :
    (∑ i, (column b i).comp (LinearMap.applyₗ (b i))) =
      LinearMap.id (R := ℂ) (M := V →ₗ[ℂ] W) := by
  refine LinearMap.ext fun f => LinearMap.ext fun x => ?_
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  have he := congrArg f (b.sum_repr x)
  rw [map_sum] at he
  simp only [map_smul] at he
  exact he

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

theorem trace_hom (b : Module.Basis ι ℂ V) (c : Module.Basis κ ℂ W)
    (A : Module.End ℂ (V →ₗ[ℂ] W)) :
    LinearMap.trace ℂ _ A = ∑ i, ∑ j, c.coord j (A (column b i (c j)) (b i)) := by
  have he : (∑ i, (column b i).comp (LinearMap.applyₗ (b i))) = (1 : Module.End ℂ (V →ₗ[ℂ] W)) :=
    columns b
  conv_lhs => rw [← mul_one A, ← he, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change LinearMap.trace ℂ _ (A.comp ((column b i).comp (LinearMap.applyₗ (b i)))) = _
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', trace_coords c]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Character
end
