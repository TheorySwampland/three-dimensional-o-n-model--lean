module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior

/-!
# Two sets of open bonds on a common window

Only the bonds inside the observed window are sampled. At fixed spins,
the two coordinates and all bonds use independent Bernoulli variables.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Arm

open StatisticalMechanics.PhaseDiagram
open XY.Current (internalBonds)

def window (t L : ℕ) : Finset Site := box L \ box (4 * t)

abbrev BondState (A : Finset Site) := Fin 2 → ↥(internalBonds A) → Bool

def opening (i : Fin 2) (e : LatticeBond) : Observable :=
  fun σ => 1 - Real.exp (-(2 * betaChi * max ((σ e.1).val i * (σ (target e)).val i) 0))

variable {A : Finset Site}

def kernel (ω : BondState A) : Observable :=
  fun σ => ∏ i, ∏ e, if ω i e then opening i e.val σ else 1 - opening i e.val σ

def connected (ω : BondState A) (i : Fin 2) : Site → Site → Prop :=
  Relation.EqvGen (fun x y => ∃ e : ↥(internalBonds A), ω i e = true ∧ e.val.1 = x ∧ target e.val = y)

def TwoCrossings (s L : ℕ) (ω : BondState A) (i : Fin 2) : Prop :=
  ∃ x ∈ cubeWall s, ∃ y ∈ cubeWall s, ¬ connected ω i x y ∧
    (∃ z ∈ cubeWall L, connected ω i x z) ∧ (∃ z ∈ cubeWall L, connected ω i y z)

def Bad (s L : ℕ) (ω : BondState A) : Prop := ∀ i, TwoCrossings s L ω i

open Classical in
def failure (t L : ℕ) : ℝ :=
  ∑ ω : BondState (window t L) with Bad (64 * t) L ω,
    ∫ σ, kernel ω σ ∂(punctured t (4 * L)).toMeasure

def BandBound (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64 * (64 * t) ≤ L →
    failure t L ≤ C * ((t : ℝ) / L) ^ a

def UncoloredBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ L : ℕ, 64 * (64 * t) ≤ L →
    ∀ᶠ n : ℕ in atTop, ∀ ω : BondState (window t L), ¬ Bad (64 * t) L ω →
    ∀ F : Observable, IsBoundedObservable F → DependsOn F (cubeWall (64 * t) : Set Site) →
      (∀ σ, 0 ≤ F σ) →
      (∫ σ, F σ * kernel ω σ ∂(punctured t (4 * L)).toMeasure) ≤
        C * ∫ σ, F σ * kernel ω σ ∂(punctured t n).toMeasure

end Arm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
