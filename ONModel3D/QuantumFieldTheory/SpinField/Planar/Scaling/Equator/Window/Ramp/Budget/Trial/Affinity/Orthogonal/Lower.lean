module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Upper
import Mathlib.Tactic.Ring

/-! Transport a perpendicular lower bound through the sum over
all signs allowed at the observed end. The common normalization
can come from a graph with the internal edges restored. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored Stress.Fixed.Construction.WallGate

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {δ : ℝ} {q : V → V}

theorem from_axis (hd : Disjoint S T) (hJ : 0 ≤ J)
    (hor : Orbit S T (graphWeight x y J) δ) (hq : ∀ i ∈ S, q i ∈ S)
    {D K : ℝ} (hD : 0 ≤ D)
    (hh : pinned S (graphWeight x y J) 1 * K ≤
      Real.exp (2*δ^2) * (joint S T (graphWeight x y J) 1 (fun _ => quarter) * D))
    (a : V → Circle) (z : Circle) :
    let W := graphWeight x y J
    (∑ r, pinned S W (orient q a r)) * K ≤
      Real.exp (3*δ^2) * ((∑ r, even S T W (orient q a r) (fun _ => z)) * D) := by
  intro W
  have hp (b : V → Circle) : 0 < pinned S W b :=
    pinned_pos S (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) b
  have hs : 0 ≤ ∑ r, pinned S W (orient q a r) :=
    Finset.sum_nonneg fun r _ => (hp _).le
  have he : (∑ r, joint S T W (orient q a r) (fun _ => quarter)) ≤
      Real.exp (δ^2) * ∑ r, even S T W (orient q a r) (fun _ => z) := by
    unfold W
    rw [← even_quarter,Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ => rotate hor (orient q a r) quarter z
  have hm := (pin_compare x y hJ hq hd a).trans
    (mul_le_mul_of_nonneg_left he (hp 1).le)
  have h₁ := mul_le_mul_of_nonneg_left hh hs
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm hD)
    (Real.exp_pos (2*δ^2)).le
  rw [show 3*δ^2 = 2*δ^2 + δ^2 by ring,Real.exp_add]
  apply le_of_mul_le_mul_left _ (hp 1)
  refine Eq.trans_le ?_ (h₁.trans (Eq.trans_le ?_ (h₂.trans_eq ?_))) <;>
    unfold W <;> ring

theorem pin_lower (hd : Disjoint S T) (hJ : 0 ≤ J)
    (hor : Orbit S T (graphWeight x y J) δ)
    (hc : ∀ t : ℝ, 0 < t → Angle.cross x y J (Angle.pinField S t) (Angle.pinField T t) ≤ δ)
    (hq : ∀ i ∈ S, q i ∈ S) (a : V → Circle) (z : Circle) :
    let W := graphWeight x y J
    (∑ r, pinned S W (orient q a r)) * pinned T W 1 ≤
      Real.exp (3*δ^2) * ((∑ r, even S T W (orient q a r) (fun _ => z)) *
        ∫ w, W w ∂XY.product V) :=
  from_axis hd hJ hor hq (total_pos (continuous_graphWeight _ _ _)
    (graphWeight_pos _ _ _)).le (axis hd hJ hc) a z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal
