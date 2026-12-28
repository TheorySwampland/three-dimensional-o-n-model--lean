module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.StripAngle

/-! # Restoring the normalization of a single common pin -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}

variable {a b : V → Circle} {δ : ℝ}

def side (S : Finset V) (x y : E → V) (J : E → ℝ) (f : V → V)
    (a : V → Circle) : ℝ :=
  ∑ r, pinned S (graphWeight x y (outside S x y J)) (orient f a r)

theorem side_pos (S : Finset V) (x y : E → V) (J : E → ℝ) (f : V → V)
    (a : V → Circle) : 0 < side S x y J f a :=
  Finset.sum_pos (fun _ _ => pinned_pos S (continuous_graphWeight _ _ _)
    (graphWeight_pos _ _ _) _) Finset.univ_nonempty

theorem one_side (T : Finset V) (x y : E → V) (J : E → ℝ) (g : V → V) :
    side T x y J g 1 * graphWeight x y (inside T x y J) 1 =
      (Fintype.card (V → Bool) : ℝ) * pinned T (graphWeight x y J) 1 := by
  simp only [side,orient_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [pinned_split T x y J]
  ring

theorem one_face (hd : Disjoint S T) (hs : Separate S T x y J) (f g : V → V)
    (a : V → Circle) (z : Circle) :
    face S T (graphWeight x y (outside (S ∪ T) x y J)) f g a 1 z *
      graphWeight x y (inside T x y J) 1 =
      (Fintype.card (V → Bool) : ℝ) * ∑ r,
        even S T (graphWeight x y (outside S x y J)) (orient f a r) (fun _ => z) := by
  have hz : spin z (1 : V → Circle) = (fun _ => z) := funext fun _ => mul_one _
  have hw : graphWeight x y (inside T x y J) (fun _ => z) =
      graphWeight x y (inside T x y J) 1 := by
    simpa only [hz] using weight_spin x y (inside T x y J) z 1
  simp only [face,orient_one,hz,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,split_right hd hs,hw,← Finset.mul_sum]
  ring

theorem Condition.single (hd : Disjoint S T) (hs : Separate S T x y J)
    (h : Condition S T x y J L) (hf : ∀ k ∈ S, f k ∈ S) (g : V → V)
    (a : V → Circle) (z : Circle) :
    let Z := ∫ w, graphWeight x y J w ∂XY.product V
    let R := face S T (graphWeight x y (outside (S ∪ T) x y J)) f g a 1 z * Z
    let D := side S x y J f a * side T x y J g 1
    R ≤ Real.exp (3*L) * D ∧ D ≤ Real.exp (3*L) * R := by
  have hc := h hf a z
  have hm := graphWeight_pos x y (inside T x y J) 1
  dsimp only at hc ⊢
  constructor
  · apply le_of_mul_le_mul_right _ hm
    rw [mul_right_comm _ _ (graphWeight x y (inside T x y J) 1),one_face hd hs,
      mul_assoc,mul_assoc (Real.exp _),mul_assoc (side S x y J f a),one_side,
      mul_left_comm (side S x y J f a),mul_left_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left hc.1 (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_right _ hm
  rw [mul_assoc,one_side,mul_assoc (Real.exp _),
    mul_right_comm _ _ (graphWeight x y (inside T x y J) 1),one_face hd hs,
    mul_left_comm (side S x y J f a),mul_assoc,mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left hc.2 (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
