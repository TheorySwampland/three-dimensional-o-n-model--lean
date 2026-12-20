module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.TorusLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.TwoPoint

/-! The periodic dot-product two-point function and its full susceptibility,
continuity/endpoint.md, lines 5–12 and 32, and continuity/boundary.md, lines 27–29. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] (N : ℕ+) (β : ℝ) (p : Site →+ T)

def pair (x y : T) : ℝ :=
  ∫ η, ⟪(η x).val, (η y).val⟫_ℝ ∂(torusLaw N β p).toMeasure

def whole : ℝ := ∑ y : T, pair N β p 0 y

theorem pair_eq (x : Site) : spinTwoPoint (torusState N β p) x = pair N β p 0 (p x) := by
  rw [spinTwoPoint, torusState, integral_periodLaw p _ (continuous_spin_inner N 0 x)]
  simp only [extendPeriod, map_zero, pair]

theorem pair_self (x : T) : pair N β p x x = 1 := by
  simp [pair, norm_eq_of_mem_sphere]

theorem pair_symm (x y : T) : pair N β p x y = pair N β p y x :=
  integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)

theorem pair_shift (x y z : T) : pair N β p (z+x) (z+y) = pair N β p x y := by
  have hc : Continuous (fun η : PeriodicConfig N T => ⟪(η x).val, (η y).val⟫_ℝ) :=
    (continuous_subtypeVal.comp (continuous_apply x)).inner (𝕜 := ℝ)
      (continuous_subtypeVal.comp (continuous_apply y))
  exact (stationary_torusLaw N β p).integral_shift z hc

theorem pair_sum (x : T) : (∑ y, pair N β p x y) = whole N β p := by
  rw [← Equiv.sum_comp (Equiv.addLeft x) (pair N β p x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simpa only [add_zero, Equiv.coe_addLeft] using pair_shift N β p 0 y x

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
end
