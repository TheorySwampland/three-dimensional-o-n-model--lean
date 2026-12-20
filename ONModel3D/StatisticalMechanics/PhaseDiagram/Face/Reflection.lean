module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.PressureBound
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.PressureLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.SheetPressure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.FieldReflection

/-! The common supporting state for the coordinate and diagonal
reflections, continuity/periodic.md, lines 40–56. Both fields tend
to zero more slowly than the surface to volume ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Face

open QuantumFieldTheory.SpinField.Critical (SkewTorus skewProjection eventually_injOn_skew)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)} {e : Fin N}
    (hm : IsMaximal β e μ) (hN : 3 ≤ N.val) (hβ : 0 < β)

private theorem dyadic_card (k : ℕ) : Fintype.card (DyadicTorus k) = (2^(k+2))^3 := by
  unfold DyadicTorus
  rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]

include hm hN hβ

theorem IsMaximal.tendsto_dyadic :
    Tendsto (fun k : ℕ => fieldState β (dyadicProjection k) e (1/(k+1:ℝ))) atTop (𝓝 μ) := by
  refine hm.tendsto_fieldState_of_pressure hN hβ (T := DyadicTorus) (p := dyadicProjection)
    eventually_injOn_dyadic (1488 * |β| + 18) ?_ (fun k => (dyadic_card k).ge)
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [dyadic_card,Nat.cast_pow]
  exact hm.le_log_fieldFactor_dyadic hk (by positivity)
    (div_le_self zero_le_one (by simp))

theorem IsMaximal.tendsto_skew (i j : Fin 3) (hij : i ≠ j) (ε : ℤ)
    (hε : ε = 1 ∨ ε = -1) :
    Tendsto (fun k : ℕ => fieldState β (skewProjection k i j ε) e (1/(k+1:ℝ))) atTop (𝓝 μ) := by
  refine hm.tendsto_fieldState_of_pressure hN hβ (T := fun k => SkewTorus k j)
    (p := fun k => skewProjection k i j ε) (eventually_injOn_skew i j ε hij hε)
    (2 * (1488 * |β| + 18) + 16 * |β|) ?_ (fun k => by rw [card_skewTorus]; omega)
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [card_skewTorus,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  have hd := hm.le_log_fieldFactor_dyadic hk (h := 1/(k+1:ℝ)) (by positivity)
    (div_le_self zero_le_one (by simp))
  linarith only [hd,sheet_log_fieldFactor k hij hε β e (1/(k+1:ℝ))]

theorem IsMaximal.reflectionPositive : IsReflectionPositiveState μ.toMeasure :=
  reflectionPositive_of_fields hm.stationary (hm.pure hN hβ) hm.gibbs hβ.le e
    (hm.tendsto_dyadic hN hβ) (hm.tendsto_skew hN hβ)

end Face

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
