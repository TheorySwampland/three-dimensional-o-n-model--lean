module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Price

/-! # Exchange of the two signed-ended comparisons -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}

variable {a b : V → Circle} {δ : ℝ}

theorem face_pos (S T : Finset V) (x y : E → V) (J : E → ℝ) (f g : V → V)
    (a b : V → Circle) (z : Circle) :
    0 < face S T (graphWeight x y J) f g a b z :=
  Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => even_pos _ _ _ _ _ _ _)
    Finset.univ_nonempty) Finset.univ_nonempty

omit [Fintype V] [DecidableEq V] in
theorem spin_inv (z : Circle) (a : V → Circle) :
    spin z⁻¹ (spin z a) = a := funext fun _ => inv_mul_cancel_left _ _

theorem face_swap (hd : Disjoint S T) (x y : E → V) (J : E → ℝ) (f g : V → V)
    (a b : V → Circle) (z : Circle) :
    face S T (graphWeight x y J) f g a b z =
      face T S (graphWeight x y J) g f b a z⁻¹ := by
  unfold face
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← even_spin S T x y J z⁻¹,spin_inv,even_swap hd]

omit [Fintype V] [DecidableEq V] in
theorem orient_negative (g : V → V) (s : V → Bool) : orient g (-1) s = -1 := by
  funext i
  simp [orient,positive,reflect]

theorem face_negative (S T : Finset V) (W : (V → Circle) → ℝ) (f g : V → V)
    (a : V → Circle) (z : Circle) :
    face S T W f g a (-1) z = face S T W f g a 1 z := by
  simp only [face,orient_one,orient_negative,spin_neg,even_neg]

theorem Condition.other (hd : Disjoint S T) (hs : Separate S T x y J)
    (h : Condition T S x y J L) (f : V → V) (hg : ∀ k ∈ T, g k ∈ T)
    (b : V → Circle) (z : Circle) :
    let Z := ∫ w, graphWeight x y J w ∂XY.product V
    let R := face S T (graphWeight x y (outside (S ∪ T) x y J)) f g 1 b z * Z
    let D := side S x y J f 1 * side T x y J g b
    R ≤ Real.exp (3*L) * D ∧ D ≤ Real.exp (3*L) * R := by
  dsimp only
  rw [face_swap hd,Finset.union_comm,mul_comm (side S x y J f 1)]
  exact h.single hd.symm hs.symm hg f b z⁻¹

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
