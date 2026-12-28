module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Face

/-! # Two free signs, either or both marked at an end -/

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

omit [Fintype V] [DecidableEq V] in
theorem first_sign (i : V) :
    Transform (-1) i (fun r _ => sign (r i)) (fun _ => 1) := by
  intro r s
  cases e : r i <;> simp [sign,factorSign,e]

omit [Fintype V] [DecidableEq V] in
theorem second_sign (i u : V) :
    Transform (-1) i (fun _ s => sign (s u)) (fun s => sign (s u)) := by
  intro r s
  dsimp only
  rw [choice_apply]
  cases e : r i <;> simp [sign,factorSign]

omit [Fintype V] [DecidableEq V] in
theorem both_signs (i u : V) :
    Transform 1 i (fun r s => sign (r i) * sign (s u)) (fun s => sign (s u)) := by
  intro r s
  dsimp only
  rw [choice_apply]
  cases e : r i <;> simp [sign,factorSign]

def signedMass (S T : Finset V) (W : (V → Circle) → ℝ)
    (f g : V → V) (a b : V → Circle) (ε : ℝ)
    (α β : (V → Bool) → ℝ) :=
  ∑ r, ∑ s, α r * β s * parity S T W ε (orient f a r) (orient g b s)

theorem marked_assignments (x y : E → V) (J : E → ℝ) (hd : Disjoint S T)
    (hi : i ∈ S) (hj : j ∈ T)
    (hf : ∀ w ∈ S, f w ∈ S) (hg : ∀ w ∈ T, g w ∈ T) (a b : V → Circle)
    (hl : OnPins (S ∪ T) l) (hk : OnPins (S ∪ T) k)
    (he : ε^2 = 1) (ha : Transform ε i A α) (hb : Transform ε j B β)
    (hc : ∀ r s p q, monomial l (merge S r p) * monomial k (merge S s q) = A r s * B p q) :
    marked S T x y J (Chart.normal i f a) (Chart.normal j g b) l k =
      signedMass S T (graphWeight x y J) f g a b ε α β := by
  apply mul_left_cancel₀ (signCount_pos V).ne'
  rw [marked_split x y J hd (Chart.normal_supported hi hf _) (Chart.normal_supported hj hg _) hl hk]
  simp only [hc,Chart.normal]
  simpa only [spin_one,signedMass] using assignments S T x y J he ha hb f g a b 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
