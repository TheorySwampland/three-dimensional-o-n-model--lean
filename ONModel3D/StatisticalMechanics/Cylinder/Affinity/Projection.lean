module

public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Conjugate

/-! The first layer may be fixed after projecting the translated heat trace to any given internal type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity

open MeasureTheory Facing Stationary Filter
open Vacuum (turn)
open Copy (combined)
open Direction (north layerMean)
open Cylinder.Frame (normal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal ComplexConjugate Topology

variable {N L d : ℕ+} {β ρ : ℝ} {m r : ℕ}

variable {R : Action N d}

theorem integral_averaged (β : ℝ) (hR : IsType R) (r : ℕ) (y : Square L)
    (μ : Measure (Layer N L)) [IsProbabilityMeasure μ] :
    (∫ z, averaged β R r y z ∂μ.prod (Stationary.law N L β)) =
      ∫ g, conj (LinearMap.trace ℂ _ (R g)) * (overlap μ β r g y : ℂ)
        ∂haar (GroupO N) := by
  have hi : Integrable (Function.uncurry (test β R r y))
      ((haar (GroupO N)).prod (μ.prod (Stationary.law N L β))) :=
    FixedCenter.Large.Charge.integrable_of_continuous _ (continuous_test β hR r y)
  refine (integral_integral_swap hi).symm.trans ?_
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [test, overlap, integral_const_mul, integral_complex_ofReal]

theorem oriented (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) (hR : IsType R) (y : Square L) :
    Projected.F β (Vacuum.lead N L β) R (half L r) y =
      (Shape.theta N L β r : ℂ) *
      ∫ g, conj (LinearMap.trace ℂ _ (R g)) * (I β r g y : ℂ) ∂haar (GroupO N) := by
  unfold I
  rw [← integral_averaged β hR, Facing.average (F := averaged β R r y) β
    (continuous_averaged β hR r y).stronglyMeasurable (averaged_turn β hR r y),
    independent, integral_averaged β hR, ← integral_const_mul, Projected.F]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  dsimp only
  rw [twist hβ hL hr, mul_left_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity
end
