module

public import ONModel3D.StatisticalMechanics.Cylinder.Unitary.Definition
import Mathlib.Tactic

/-! Pullbacks on the second layer form a unitary action.
The product rule follows from the inverse-rotation convention in
the combined layer homeomorphism. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

variable {N L d : ℕ+} (μ : Measure (Layer N L)) [IsProbabilityMeasure μ] (β : ℝ)

theorem U_ae (g : GroupO N) (y : Square L) (v : W μ β) :
    ⇑(U μ β g y v) =ᵐ[law μ β] fun z => v (z.1,Copy.combined g y z.2) :=
  Lp.coeFn_compMeasurePreserving v (preserving μ β g y)

theorem U_memLp (g : GroupO N) (y : Square L) {f : Pair N L → ℂ} (hf : MemLp f 2 (law μ β)) :
    ⇑(U μ β g y (hf.toLp f)) =ᵐ[law μ β] fun z => f (z.1,Copy.combined g y z.2) :=
  (hf.comp_measurePreserving (preserving μ β g y)).coeFn_toLp

theorem U_one (v : W μ β) : U μ β 1 0 v = v := by
  refine Lp.ext ((U_ae μ β 1 0 v).trans ?_)
  change (v ∘ act (1 : GroupO N) (0 : Square L)) =ᵐ[law μ β] v
  rw [act_one]
  exact Filter.EventuallyEq.rfl

theorem U_mul (g h : GroupO N) (y z : Square L) (v : W μ β) :
    U μ β (g*h) (y+z) v = U μ β g y (U μ β h z v) := by
  have hm := (preserving μ β h z).comp (preserving μ β g y)
  have he := (Lp.coeFn_compMeasurePreserving v hm).symm
  rw [Lp.compMeasurePreserving_comp_apply] at he
  refine Lp.ext ((U_ae μ β (g*h) (y+z) v).trans ?_)
  change (v ∘ act (g*h) (y+z)) =ᵐ[law μ β] _
  rw [act_mul]
  exact he

theorem U_inv (g : GroupO N) (y : Square L) (v : W μ β) :
    U μ β g⁻¹ (-y) (U μ β g y v) = v := by
  rw [← U_mul, inv_mul_cancel, neg_add_cancel, U_one]

theorem U_mul_inv (g : GroupO N) (y : Square L) (v : W μ β) :
    U μ β g y (U μ β g⁻¹ (-y) v) = v := by
  rw [← U_mul, mul_inv_cancel, add_neg_cancel, U_one]

theorem U_norm (g : GroupO N) (y : Square L) (v : W μ β) : ‖U μ β g y v‖ = ‖v‖ :=
  Lp.norm_compMeasurePreserving v (preserving μ β g y)

theorem U_inner (g : GroupO N) (y : Square L) (v w : W μ β) :
    ⟪U μ β g y v,U μ β g y w⟫_ℂ = ⟪v,w⟫_ℂ :=
  (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (U μ β g y)).mp (U_norm μ β g y) v w

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary
end
