module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Strip

/-! # Removing the two local weights preserves the angular bounds -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}

variable {a b : V → Circle} {δ : ℝ}

def Rotation (S T : Finset V) (W : (V → Circle) → ℝ) (L : ℝ) : Prop :=
  ∀ a b : V → Circle, ∀ z : Circle, even S T W a (fun i => z*b i) ≤
    Real.exp L * even S T W a b

theorem strip_angle (hd : Disjoint S T) (hs : Separate S T x y J)
    (h : Rotation S T (graphWeight x y J) L) :
    Rotation S T (graphWeight x y (outside (S ∪ T) x y J)) L := by
  intro a b z
  have hu : even S T (graphWeight x y J) a (spin z b) ≤ _ := h a b z
  rw [even_both hd hs,even_both hd hs,weight_spin,mul_left_comm (Real.exp _)] at hu
  exact le_of_mul_le_mul_left hu (mul_pos (graphWeight_pos _ _ _ _) (graphWeight_pos _ _ _ _))

theorem strip_orbit (hd : Disjoint S T) (hs : Separate S T x y J)
    (h : Orbit S T (graphWeight x y J) δ) :
    Orbit S T (graphWeight x y (outside (S ∪ T) x y J)) δ := by
  refine ⟨h.nonneg,?_,strip_angle hd hs h.rotate⟩
  intro a b
  have hu : |joint S T (graphWeight x y J) a b - joint S T (graphWeight x y J) a (-b)| ≤ _ :=
    h.odd a b
  rw [joint_both hd hs,joint_both hd hs,weight_neg,← mul_sub,abs_mul,even_both hd hs,
    mul_left_comm (2 * δ)] at hu
  have hp := mul_pos (graphWeight_pos x y (inside S x y J) a)
    (graphWeight_pos x y (inside T x y J) b)
  rw [abs_of_pos hp] at hu
  exact le_of_mul_le_mul_left hu hp

theorem Rotation.compare {W : (V → Circle) → ℝ} (h : Rotation S T W L)
    (a b : V → Circle) (z w : Circle) :
    even S T W a (spin z b) ≤ Real.exp L * even S T W a (spin w b) := by
  have ht := h a (spin w b) (z / w)
  rw [show (fun i => z / w * spin w b i) = spin z b by
    funext i; simp only [spin,← mul_assoc,div_mul_cancel]] at ht
  exact ht

theorem Rotation.face_le {W : (V → Circle) → ℝ} (h : Rotation S T W L)
    (f g : V → V) (a b : V → Circle) (z w : Circle) :
    face S T W f g a b z ≤ Real.exp L * face S T W f g a b w := by
  simp only [face,Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => h.compare _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
