module

public import ONModel3D.StatisticalMechanics.Cylinder.Unitary.Real
import Mathlib.Tactic

/-! Continuous real kernels give Hilbert vectors. Their inner
products are the real integrals in the affinity formula, both
before and after rotation and translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

variable {N L d : ℕ+} (μ : Measure (Layer N L)) [IsProbabilityMeasure μ] (β : ℝ)

theorem mem (F : C(Pair N L,ℝ)) : MemLp (⇑F) 2 (law μ β) :=
  ContinuousMap.memLp _ ℝ F

def lift (F : C(Pair N L,ℝ)) := vector μ β (mem μ β F)

variable (F K : C(Pair N L,ℝ))

theorem lift_ae : ⇑(lift μ β F) =ᵐ[law μ β] fun z => (F z : ℂ) :=
  vector_ae μ β _

theorem lift_sub : lift μ β (F-K) = lift μ β F - lift μ β K :=
  vector_sub μ β (mem μ β F) (mem μ β K)

theorem inner_lift :
    ⟪lift μ β F,lift μ β K⟫_ℂ = ((∫ z, F z * K z ∂law μ β : ℝ) : ℂ) :=
  inner_vector μ β _ _

theorem norm_lift_sq : ‖lift μ β F‖ ^ 2 = ∫ z, F z ^ 2 ∂law μ β :=
  norm_vector_sq μ β _

theorem norm_sub_sq :
    ‖lift μ β F - lift μ β K‖ ^ 2 = ∫ z, (F z - K z) ^ 2 ∂law μ β := by
  rw [← lift_sub, norm_lift_sq]
  rfl

theorem lift_U_ae (g : GroupO N) (y : Square L) (F : C(Pair N L,ℝ)) :
    ⇑(U μ β g y (lift μ β F)) =ᵐ[law μ β] fun z => (F (z.1,Copy.combined g y z.2) : ℂ) :=
  vector_U_ae μ β g y _

theorem inner_U_lift (g : GroupO N) (y : Square L) (F K : C(Pair N L,ℝ)) :
    ⟪lift μ β F,U μ β g y (lift μ β K)⟫_ℂ =
      ((∫ z, F z * K (z.1,Copy.combined g y z.2) ∂law μ β : ℝ) : ℂ) :=
  inner_U_vector μ β g y _ _

theorem inner_U_lift_prod (g : GroupO N) (y : Square L) (F K : C(Pair N L,ℝ)) :
    ⟪lift μ β F,U μ β g y (lift μ β K)⟫_ℂ =
      ((∫ s, ∫ v, F (s,v) * K (s,Copy.combined g y v) ∂Stationary.law N L β ∂μ : ℝ) : ℂ) := by
  rw [inner_U_lift, integral_prod]
  exact (mem μ β F).integrable_mul ((mem μ β K).comp_measurePreserving (preserving μ β g y))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary
end
