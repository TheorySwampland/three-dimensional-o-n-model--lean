module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Reversal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Detach

/-! # Pairing an assignment with its common reversal -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {i j u v : V} {a b : V → Circle}

open Critical.AxialComparison
variable {P Q : Chart V} {l k : V → ℕ}

variable {ε : ℝ} {A B : (V → Bool) → (V → Bool) → ℝ} {α β : (V → Bool) → ℝ}

def parity (S T : Finset V) (W : (V → Circle) → ℝ) (ε : ℝ) (a b : V → Circle) :=
  (joint S T W a b + ε * joint S T W a (-b)) / 2

def reverse (c : Bool) (a : V → Circle) := if c then a else -a

omit [Fintype V] [DecidableEq V] in
theorem spin_reverse (w : Circle) (c : Bool) (a : V → Circle) :
    spin w (reverse c a) = reverse c (spin w a) := by
  cases c <;> simp [reverse,spin_neg]

def factorSign (ε : ℝ) (c : Bool) := if c then (1:ℝ) else ε

theorem paired (S T : Finset V) (x y : E → V) (J : E → ℝ) (he : ε^2 = 1)
    (r p : Bool) (a b : V → Circle) :
    factorSign ε r * factorSign ε p *
      joint S T (graphWeight x y J) (reverse r a) (reverse p b) +
    factorSign ε r * factorSign ε (!p) *
      joint S T (graphWeight x y J) (reverse r a) (reverse (!p) b) =
      2 * parity S T (graphWeight x y J) ε a b := by
  cases r <;> cases p <;> simp [factorSign,reverse,parity,joint_neg_left,← sq,he] <;>
    ring

def Transform (ε : ℝ) (i : V) (A : (V → Bool) → (V → Bool) → ℝ)
    (α : (V → Bool) → ℝ) : Prop :=
  ∀ r s, A r (choice (r i) s) = factorSign ε (r i) * α s

omit [Fintype V] [DecidableEq V] in
theorem reverse_choice (i : V) (f : V → V) (a : V → Circle) (r s : V → Bool) :
    axial i f a r (choice (r i) s) = reverse (r i) (orient f a s) := axial_choice _ _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
