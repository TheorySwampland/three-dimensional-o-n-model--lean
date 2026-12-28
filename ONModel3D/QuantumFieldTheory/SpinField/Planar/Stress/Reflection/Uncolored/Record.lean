module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Comparison
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# A record with one free transverse sign per cluster

The likelihood times the internal Boltzmann weight is invariant under
cluster reflections. Only boundary contacts need to have the signs of
their representatives. This permits a common reflection of all clusters
that stay off the boundary.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge LayerBridge.Twist MeasureTheory Filter

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

structure IsRecord (S B : Finset V) (x y : E → V) (L : E → ℝ) (q : V → V)
    (F : (V → Circle) → ℝ) : Prop where
  maps : ∀ i ∈ S, q i ∈ S
  nonneg : ∀ a, 0 ≤ F a
  continuous : Continuous F
  support : ∀ z w, (∀ i ∈ S, z i = w i) → F z = F w
  compatible : ∀ a, F a ≠ 0 → Compatible B q a
  invariant : ∀ a r, F (flip q r a) * graphWeight x y (inside S x y L) (flip q r a) =
    F a * graphWeight x y (inside S x y L) a

variable {S O T B : Finset V} {x y : E → V} {J L : E → ℝ} {C : ℝ} {q : V → V}
  {F : (V → Circle) → ℝ}

namespace IsRecord

theorem sum_marginal (hf : IsRecord S B x y L q F) (a : V → Circle) :
    let W := graphWeight x y L
    let U := graphWeight x y (outside S x y L)
    (∑ r, F (flip q r a) * marginal S W (flip q r a)) =
      F a * graphWeight x y (inside S x y L) a *
        ((∑ r, pinned S U (flip q r a)) / ∫ z, W z ∂XY.product V) := by
  intro W U
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold marginal W U
  rw [Uncolored.pinned_split, ← mul_div_assoc, ← mul_assoc, hf.invariant, mul_div_assoc]

theorem sum_given (hf : IsRecord S B x y L q F) (a b : V → Circle) (T : Finset V) :
    let W := graphWeight x y L
    let U := graphWeight x y (outside S x y L)
    (∑ r, F (flip q r a) * given S T W (flip q r a) b) =
      F a * graphWeight x y (inside S x y L) a *
        ((∑ r, joint S T U (flip q r a) b) / pinned T W b) := by
  intro W U
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold given W U
  rw [joint_split, ← mul_div_assoc, ← mul_assoc, hf.invariant, mul_div_assoc]

theorem pin_lower (hf : IsRecord S B x y L q F) (h : Boundary S x y L B)
    (hL : 0 ≤ L) (hd : Disjoint S T) (hp : PinBound (graphWeight x y L) S T C)
    (a : V → Circle) :
    (∑ r, F (flip q r a) * marginal S (graphWeight x y L) (flip q r a)) ≤
      C * ∑ r, F (flip q r a) * given S T (graphWeight x y L) (flip q r a) (fun _ => quarter) := by
  rw [hf.sum_marginal, hf.sum_given]
  by_cases hz : F a = 0
  · simp [hz]
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h.lower_sum hL hf.maps hd (hf.compatible a hz) hp)
    (mul_nonneg (hf.nonneg a) (graphWeight_pos _ _ _ _).le)

theorem orbit_le (hf : IsRecord S B x y L q F) (h : Boundary S x y L B)
    (H : Separates x y J L S O T) (hC : 0 ≤ C) (hp : PinBound (graphWeight x y L) S T C)
    (a : V → Circle) :
    (∑ r, F (flip q r a) * marginal S (graphWeight x y L) (flip q r a)) ≤
      C^2 * ∑ r, F (flip q r a) * marginal S (graphWeight x y J) (flip q r a) := by
  rw [sq, mul_assoc]
  refine (hf.pin_lower h H.nonneg (Disjoint.mono_left H.observed H.disjoint) hp a).trans
    (mul_le_mul_of_nonneg_left ?_ hC)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (given_constant_upper H hC hp _ _) (hf.nonneg _)

/-- Restoring the deleted exterior costs at most the square of the
aligned-to-perpendicular partition ratio. -/
theorem average_le (hf : IsRecord S B x y L q F) (h : Boundary S x y L B)
    (H : Separates x y J L S O T) (hC : 0 ≤ C) (hp : PinBound (graphWeight x y L) S T C) :
    Twist.average (graphWeight x y L) F ≤ C^2 * Twist.average (graphWeight x y J) F := by
  let G (J : E → ℝ) (a : V → Circle) := F a * marginal S (graphWeight x y J) a
  have hc (J) : Continuous (G J) :=
    hf.continuous.mul (continuous_marginal S (continuous_graphWeight _ _ _))
  have hs (J) : Continuous (fun a => ∑ r, G J (flip q r a)) :=
    continuous_finsetSum _ fun r _ => (hc J).comp (continuous_flip _ _)
  have hi := integral_mono (μ := XY.product V)
    ((hs L).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((hs J).const_mul (C^2)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun a => hf.orbit_le h H hC hp a)
  rw [integral_const_mul, integral_sum_flip q (hc L), integral_sum_flip q (hc J),
    mul_left_comm (C^2)] at hi
  rw [← integral_marginal (continuous_graphWeight _ _ _) hf.continuous hf.support,
    ← integral_marginal (continuous_graphWeight _ _ _) hf.continuous hf.support]
  exact le_of_mul_le_mul_left hi (by positivity)

end IsRecord

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
