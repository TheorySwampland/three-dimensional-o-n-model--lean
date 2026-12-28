module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Definition

/-! # Sign words on representatives of two distinct colors -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory Critical.AxialComparison Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

open StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist

variable {S T : Finset V} {x y : E → V} {J : E → ℝ}
variable {f g : V → V} {a b c d : V → ℝ} {k l : V → ℕ}

def OnPins (S : Finset V) (l : V → ℕ) : Prop :=
  ∀ b c, monomial l (merge S b c) = monomial l b

theorem on_zero (S : Finset V) : OnPins S 0 := fun b c => by simp only [monomial_zero]

def pairLabel (i j : V) : V → ℕ := Pi.single i (1:ℕ) + Pi.single j 1

theorem pairLabel_eval (i j : V) (r : V → Bool) :
    monomial (pairLabel i j) r = sign (r i) * sign (r j) := by
  rw [pairLabel,monomial_add,sign_single,sign_single]

theorem on_pair {i j : V} (hi : i ∈ S) (hj : j ∈ S) : OnPins S (pairLabel i j) :=
  fun _ _ => by simp only [pairLabel_eval,merge,ite_eq_left hi,ite_eq_left hj]

theorem sign_sum (S : Finset V) (F G : (V → Bool) → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ d, F (merge S a c) * G (merge S b d)) =
      signCount V * ((∑ a, F a) * ∑ b, G b) := by
  simp only [← Finset.mul_sum,← Finset.sum_mul,merge_sum,signCount,sq]
  ring

theorem owner_weight (S : Finset V) (x y : E → V) (hf : ∀ i ∈ S, f i ∈ S)
    (J : E → ℝ) (a : V → ℝ) (u : V → I) (r c : V → Bool) :
    boltzmann Finset.univ (powers x y (vertical S f))
      (edges S x y J a u) (merge S r c) =
      Real.exp (interaction x y J (fix S (labels f a r) (signedCoordinate u c))) := by
  rw [boltzmann,energy_edges,vertical_coordinates S hf]

theorem sign_plane (x y : E → V) (J : E → ℝ)
    (hf : ∀ i ∈ S, f i ∈ S) (hg : ∀ i ∈ S, g i ∈ S)
    (hl : OnPins S l) (hk : OnPins S k) (a b : V → ℝ) (u : V → I) :
    (∑ r, ∑ s, ∑ c, ∑ d, monomial l r * monomial k s *
      plane S x y ∅ J (labels f a r) (labels g b s) 0 (signedPair u c d)) =
      signCount V * (numerator Finset.univ (powers x y (vertical S f)) (edges S x y J a u) l *
        numerator Finset.univ (powers x y (vertical S g)) (edges S x y J b (otherBlock u)) k) := by
  let F (r) := boltzmann Finset.univ (powers x y (vertical S f))
    (edges S x y J a u) r * monomial l r
  let G (s) := boltzmann Finset.univ (powers x y (vertical S g))
    (edges S x y J b (otherBlock u)) s * monomial k s
  refine Eq.trans ?_ (sign_sum S F G)
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [F,G,hl _ _,hk _ _,owner_weight S x y hf,owner_weight S x y hg,plane,
    signedPair,zero_mul,Real.exp_zero,mul_one]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
