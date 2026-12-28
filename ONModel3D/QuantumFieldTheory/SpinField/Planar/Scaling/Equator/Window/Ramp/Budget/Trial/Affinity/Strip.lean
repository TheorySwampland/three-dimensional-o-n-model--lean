module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Fixture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Pin

/-! # Removing the interactions internal to the two observed sets -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}

variable {a b : V → Circle} {δ : ℝ}

omit [Fintype V] [Fintype E] in
theorem inside_other (hd : Disjoint S T) (x y : E → V) (J : E → ℝ) :
    inside T x y (outside S x y J) = inside T x y J := by
  funext e
  by_cases h : x e ∈ T ∧ y e ∈ T
  · simp [inside,outside,h,Finset.disjoint_left.mp hd.symm h.1]
  simp [inside,h]

omit [Fintype V] [Fintype E] in
theorem outside_both (hs : Separate S T x y J) :
    outside T x y (outside S x y J) = outside (S ∪ T) x y J := by
  funext e
  by_cases h : J e = 0
  · simp [outside,h]
  rcases hs e h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> simp [outside,h₁,h₂]

omit [Fintype V] [DecidableEq V] [Fintype E] in
theorem Separate.symm (hs : Separate S T x y J) :
    Separate T S x y J := fun _ h => (hs _ h).symm

omit [Fintype V] [DecidableEq V] in
theorem weight_spin (x y : E → V) (J : E → ℝ) (w : Circle) (a : V → Circle) :
    graphWeight x y J (spin w a) = graphWeight x y J a := by
  simp only [graphWeight,spin,mul_div_mul_left_eq_div]

omit [Fintype V] [DecidableEq V] in
theorem weight_neg (x y : E → V) (J : E → ℝ) (a : V → Circle) :
    graphWeight x y J (-a) = graphWeight x y J a := by
  rw [← spin_minus_one,weight_spin]

theorem split_right (hd : Disjoint S T) (hs : Separate S T x y J) (a b : V → Circle) :
    even S T (graphWeight x y (outside S x y J)) a b =
      graphWeight x y (inside T x y J) b *
        even S T (graphWeight x y (outside (S ∪ T) x y J)) a b := by
  rw [even_swap hd,Orthogonal.split_even,inside_other hd,outside_both hs,even_swap hd.symm]

theorem joint_both (hd : Disjoint S T) (hs : Separate S T x y J) (a b : V → Circle) :
    joint S T (graphWeight x y J) a b =
      graphWeight x y (inside S x y J) a * graphWeight x y (inside T x y J) b *
        joint S T (graphWeight x y (outside (S ∪ T) x y J)) a b := by
  rw [joint_split S x y J,joint_comm hd,joint_split T,inside_other hd,outside_both hs,
    joint_comm hd.symm,mul_assoc]

theorem even_both (hd : Disjoint S T) (hs : Separate S T x y J) (a b : V → Circle) :
    even S T (graphWeight x y J) a b =
      graphWeight x y (inside S x y J) a * graphWeight x y (inside T x y J) b *
        even S T (graphWeight x y (outside (S ∪ T) x y J)) a b := by
  rw [Orthogonal.split_even,split_right hd hs,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
