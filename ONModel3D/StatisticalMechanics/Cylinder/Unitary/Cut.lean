module

public import ONModel3D.StatisticalMechanics.Cylinder.Unitary.Lift
import Mathlib.Tactic

/-! Measurable restrictions of a continuous kernel. The squared
error is the mass discarded by the cutoff. Two supports that
cannot meet after the second-layer motion have zero pairing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary

open MeasureTheory Representation
open scoped InnerProductSpace ComplexConjugate

variable {N L d : ℕ+} (μ : Measure (Layer N L)) [IsProbabilityMeasure μ] (β : ℝ)
variable (F : C(Pair N L,ℝ)) {S T : Set (Pair N L)} (hS : MeasurableSet S)

def cut (hS : MeasurableSet S) : W μ β :=
  vector μ β ((mem μ β F).indicator hS.nullMeasurableSet)

theorem cut_ae : ⇑(cut μ β F hS) =ᵐ[law μ β] fun z => ((S.indicator F z : ℝ) : ℂ) :=
  vector_ae μ β _

theorem cut_sq : ‖cut μ β F hS‖ ^ 2 = ∫ z in S, F z ^ 2 ∂law μ β := by
  rw [cut, norm_vector_sq, ← integral_indicator hS]
  simp_rw [sq,Set.indicator_mul]

theorem cut_sub : lift μ β F - cut μ β F hS = cut μ β F hS.compl := by
  refine Lp.ext ((Lp.coeFn_sub _ _).trans (Filter.EventuallyEq.trans ?_ (cut_ae μ β F hS.compl).symm))
  filter_upwards [lift_ae μ β F, cut_ae μ β F hS] with z hz hz'
  rw [Pi.sub_apply, hz, hz', Set.indicator_compl, Pi.sub_apply, Complex.ofReal_sub]

theorem error_sq :
    ‖lift μ β F - cut μ β F hS‖ ^ 2 = ∫ z in Sᶜ, F z ^ 2 ∂law μ β := by
  rw [cut_sub, cut_sq]

theorem cut_le : ‖cut μ β F hS‖ ≤ ‖lift μ β F‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), cut_sq, norm_lift_sq]
  exact setIntegral_le_integral (by simp_rw [sq]; exact (mem μ β F).integrable_mul (mem μ β F))
    (ae_of_all _ fun z => sq_nonneg _)

theorem inner_U_cut (K : C(Pair N L,ℝ)) (hT : MeasurableSet T)
    (g : GroupO N) (y : Square L)
    (hd : ∀ z ∈ S, (z.1,Copy.combined g y z.2) ∉ T) :
    ⟪cut μ β F hS,U μ β g y (cut μ β K hT)⟫_ℂ = 0 := by
  rw [cut, cut, inner_U_vector]
  have he (z : Pair N L) :
      S.indicator F z * T.indicator K (z.1,Copy.combined g y z.2) = 0 := by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_notMem (hd z hz),mul_zero]
    rw [Set.indicator_of_notMem hz,zero_mul]
  simp only [he, integral_zero, Complex.ofReal_zero]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Unitary
end
