module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Seam
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Projection
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The surface error in the dyadic chart for continuity/quenched.md,
lines 29–33 and 80. The omitted sites and the outer layer together
have cardinality equal to the torus volume minus the inner cube. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter StatMech.FrontierA QuantumFieldTheory.SpinField.Critical.Tail

abbrev chartRadius (k : ℕ) := Layer.radius k

theorem card_dyadic_torus (k : ℕ) :
    Fintype.card (DyadicTorus k) = isingDyadicSide k ^ 3 :=
  isingDyadicTorus_card 3 k

private theorem eventually_halfSide_ge : ∀ᶠ k in atTop, 3 ≤ Layer.halfSide k := by
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact le_trans (by decide : 3 ≤ (2:ℕ)^2)
    (Nat.pow_le_pow_right (by decide) (by omega : 2 ≤ k+1))

theorem eventually_injOn_chart :
    ∀ᶠ k in atTop, Set.InjOn (dyadicProjection k)
      (↑(neighborhood (box (chartRadius k + 1))) : Set Site) := by
  filter_upwards [eventually_halfSide_ge] with k hk using Layer.injective_chart hk

theorem eventually_chart_bound :
    ∀ᶠ k in atTop,
      ((Fintype.card (DyadicTorus k) : ℝ) - (box (chartRadius k + 1)).card) +
        ((box (chartRadius k + 1) \ box (chartRadius k)).card : ℝ) ≤
          32 * (isingDyadicSide k : ℝ)^2 := by
  filter_upwards [eventually_halfSide_ge] with k hk
  have hL : isingDyadicSide k = 2 * chartRadius k + 6 := by
    rw [isingDyadicSide_eq, Layer.double_halfSide, chartRadius, Layer.radius]
    omega
  rw [card_dyadic_torus, Finset.card_sdiff_of_subset (Pressure.box_succ _),
    Nat.cast_sub (Finset.card_le_card (Pressure.box_succ _)), Pressure.box_card,
    Pressure.box_card, hL]
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) (chartRadius k), sq_nonneg (chartRadius k : ℝ)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
