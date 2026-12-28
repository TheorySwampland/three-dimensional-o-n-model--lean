module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern.Defect
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Angle

/-! The reference weights in the reconstruction are the original
pinned partition integrals. Flipping the second colour inverts all
angles and preserves the joint mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)

variable {V E : Type}

theorem invert_angle (a : V → Circle) (f g : V → V) (u v : V → Bool) :
    Pin.angle a f g u (minus v) = (Pin.angle a f g u v)⁻¹ := by
  funext i
  cases h : v (g i) <;> simp [Pin.angle,minus,orient,reflect,h]

variable [Fintype V] [DecidableEq V] [Fintype E]
    (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (a b : V → Circle) (f g h k : V → V)

def side (S : Finset V) (x y : E → V) (J : E → ℝ)
    (a : V → Circle) (f g : V → V) : Test V :=
  fun u v => pinned S (graphWeight x y (outside S x y J)) (Pin.angle a f g u v)

def both (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (a b : V → Circle) (f g h k : V → V) : Kernel V :=
  fun u v w z => joint S T (graphWeight x y (outside (S ∪ T) x y J))
    (Pin.angle a f g u v) (Pin.angle b h k w z)

theorem side_nonneg (u v : V → Bool) : 0 ≤ side S x y J a f g u v :=
  (pinned_pos S (continuous_graphWeight ..) (graphWeight_pos _ _ _) _).le

theorem reflects_side : Reflects (side S x y J a f g) := by
  intro u v
  unfold side
  rw [invert_angle]
  have h := Affinity.Orthogonal.invert S ∅ x y (outside S x y J)
    (Pin.angle a f g u v) (Pin.angle a f g u v)
  have he (a : V → Circle) : fixAngles S a a = a := by funext i; simp [fixAngles]
  simpa only [joint,Finset.union_empty,he] using h

theorem together_both : Together (both S T x y J a b f g h k) := by
  intro u v w z
  unfold both
  rw [invert_angle,invert_angle]
  exact Affinity.Orthogonal.invert ..


def error (S T : Finset V) (x y : E → V) (J : E → ℝ)
    (a b : V → Circle) (f g h k : V → V) : Kernel V :=
  defect (both S T x y J a b f g h k) (side S x y J a f g) (side T x y J b h k)
    (∫ z, graphWeight x y J z ∂XY.product V)

theorem test_error (F G : Test V) :
    test (error S T x y J a b f g h k) F G =
      pair S T x y J a b f g h k F G * (∫ z, graphWeight x y J z ∂XY.product V) -
        single S x y J a f g F * single T x y J b h k G :=
  test_defect ..

theorem test_constant (c d : V) :
    test (both S T x y J a b f g h k) (mode c false) (mode d false) =
      Pin.total S T x y J a b f g h k := by
  simp [test,both,mode,Pin.total]

theorem test_marked (c d : V) :
    test (both S T x y J a b f g h k) (mode c true) (mode d true) =
      Pin.word S T x y J a b f g h k c c d d := by
  simp [test,both,mode,Pin.word,mul_assoc]

theorem cost (c d : V) (p q : Bool) :
    |test (error S T x y J a b f g h k) (mode c p) (mode d q)| ≤
      |Pin.total S T x y J a b f g h k * (∫ z, graphWeight x y J z ∂XY.product V) -
        Pin.mass S x y J a f g * Pin.mass T x y J b h k| +
      |Pin.word S T x y J a b f g h k c c d d| *
        (∫ z, graphWeight x y J z ∂XY.product V) := by
  rw [← test_constant S T x y J a b f g h k c d,← test_marked]
  exact anchor_le (together_both S T x y J a b f g h k)
    (reflects_side S x y J a f g) (reflects_side T x y J b h k)
    (total_pos (continuous_graphWeight ..) (graphWeight_pos _ _ _)).le c d p q


theorem reassign (m n t r : V → V) :
    reroute m n t r (error S T x y J a b f g h k) =
      error S T x y J a b (m ∘ f) (n ∘ g) (t ∘ h) (r ∘ k) := rfl

theorem weight_route (m n : V → V) :
    weight (route m n (side S x y J a f g)) = Pin.mass S x y J a (m ∘ f) (n ∘ g) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pattern
end
