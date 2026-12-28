module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Strength
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.PlanarAverage
import Mathlib.Tactic.Ring

/-!
# Sign expansion with identified transverse spins

The horizontal signs on the observed set are fixed. The vertical signs
there are indexed by representatives of their prescribed clusters.
Unused sign variables are summed freely. This keeps the same finite
product prior for the observed and unobserved coordinates.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open Critical.AxialComparison
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval

variable {V E : Type} [DecidableEq V] (S : Finset V) (x y : E → V)

def horizontal (i : V) : V → ℕ := if i ∈ S then 0 else Pi.single i 1

def vertical (q : V → V) (i : V) : V → ℕ :=
  Pi.single (if i ∈ S then q i else i) 1

def powers (p : V → V → ℕ) : E ⊕ V → V → ℕ :=
  Sum.elim (fun e => p (x e) + p (y e)) (fun i => Pi.single i 1)

def fix (a f : V → ℝ) (i : V) : ℝ := if i ∈ S then a i else f i

def labels (q : V → V) (a : V → ℝ) (b : V → Bool) (i : V) : ℝ :=
  a i * sign (b (q i))

def merge (b c : V → Bool) (i : V) : Bool := if i ∈ S then b i else c i

variable [Fintype V]

def coordinates (p : V → V → ℕ) (a : V → ℝ) (u : V → I) (b : V → Bool) (i : V) : ℝ :=
  radius (cap S u) i * coeff S a i * monomial (p i) b

theorem horizontal_coordinates (a : V → ℝ) (u : V → I) (b : V → Bool) :
    coordinates S (horizontal S) a u b = fix S a (signedCoordinate u b) := by
  funext i
  by_cases hi : i ∈ S
  · simp [coordinates, horizontal, fix, coeff, cap, radius, hi]
  · simp [coordinates, horizontal, fix, coeff, cap, radius, signedCoordinate, sign_single, hi]

theorem vertical_coordinates {q : V → V} (hq : ∀ i ∈ S, q i ∈ S)
    (a : V → ℝ) (u : V → I) (b c : V → Bool) :
    coordinates S (vertical S q) a u (merge S b c) =
      fix S (labels q a b) (signedCoordinate u c) := by
  funext i
  by_cases hi : i ∈ S
  · simp [coordinates, vertical, fix, coeff, cap, radius, labels, sign_single, merge, hi, hq i hi]
  · simp [coordinates, vertical, fix, coeff, cap, radius, signedCoordinate, sign_single, merge, hi]

variable [Fintype E]

def interaction (J : E → ℝ) (f : V → ℝ) : ℝ :=
  ∑ e, J e * (f (x e) * f (y e))

theorem energy_edges (J : E → ℝ) (a : V → ℝ) (p : V → V → ℕ)
    (u : V → I) (b : V → Bool) :
    (∑ d, edges S x y J a u d * monomial (powers x y p d) b) =
      interaction x y J (coordinates S p a u b) := by
  simp only [Fintype.sum_sum_type, edges, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, interaction, powers, monomial_add, coordinates, factor,
    bondStrength]
  exact Finset.sum_congr rfl fun e _ => by ring

theorem energy_source (T : Finset V) (t : ℝ) (p : V → V → ℕ)
    (u : V → I) (b : V → Bool) :
    (∑ d, source E T t u d * monomial (powers x y p d) b) =
      t * ∑ i ∈ T, signedCoordinate u b i := by
  simp [source, powers, Fintype.sum_sum_type, sign_single, ite_mul, Finset.mul_sum,
    signedCoordinate, mul_assoc]

theorem horizontal_weight (J : E → ℝ) (a : V → ℝ) (u : V → I) (b : V → Bool) :
    boltzmann Finset.univ (powers x y (horizontal S)) (edges S x y J a u) b =
      Real.exp (interaction x y J (fix S a (signedCoordinate u b))) := by
  rw [boltzmann, energy_edges, horizontal_coordinates]

theorem vertical_weight {q : V → V} (hq : ∀ i ∈ S, q i ∈ S)
    {T : Finset V} (hd : Disjoint S T) (J : E → ℝ) (a : V → ℝ)
    (u : V → I) (b c : V → Bool) (t : ℝ) :
    boltzmann Finset.univ (powers x y (vertical S q))
      ((edges S x y J a + source E T t) u) (merge S b c) =
      Real.exp (interaction x y J (fix S (labels q a b) (signedCoordinate u c))) *
        Real.exp (t * ∑ i ∈ T, signedCoordinate u c i) := by
  have he : (∑ i ∈ T, signedCoordinate u (merge S b c) i) =
      ∑ i ∈ T, signedCoordinate u c i :=
    Finset.sum_congr rfl fun i hi => by
      simp [signedCoordinate, merge, Finset.disjoint_left.mp hd.symm hi]
  simp only [boltzmann, Pi.add_apply, add_mul, Finset.sum_add_distrib, energy_edges,
    energy_source, vertical_coordinates S hq, he, Real.exp_add]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
