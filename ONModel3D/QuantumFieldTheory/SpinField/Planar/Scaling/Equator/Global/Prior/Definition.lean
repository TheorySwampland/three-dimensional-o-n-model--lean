module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Tube.Box.Rectangle
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint
public import ONModel3D.StatisticalMechanics.Translation
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! # Entropy after reading arbitrary angles in the free cube

The classical entropy is relative to product Haar measure and uses the
actual marginal law, so it is also correct for spins on the wall of the
cube. For Gibbs states, and away from the wall, the conditional mutual
information is the one already bounded for finitely many rectangles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior

open MeasureTheory InformationTheory StatisticalMechanics UniqueCFT.Entropy
open StatisticalMechanics.LayerBridge.Exterior (read)
open Plane (place layer sample record)

variable (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ)
  (J P Q : Finset Site) (Z A B : Finset Sweep.Site) (T : Finset Site)

/-- Entropy of the true spins on `P` relative to product Haar measure. -/
def entropy : ℝ := -(klDiv (ν.toMeasure.map (read P)) (reference 2 P)).toReal

/-- Conditional mutual information of the true spins on `P` and `Q` given those on `J`. -/
def cmi : ℝ := entropy ν (J ∪ P) + entropy ν (J ∪ Q) - entropy ν ((J ∪ P) ∪ Q) - entropy ν J

/-- Logarithm of the actual marginal density on `P`. -/
def score (σ : SpinConfiguration 2) : ℝ :=
  llr (ν.toMeasure.map (read P)) (reference 2 P) (read P σ)

/-- Conditional information density. Its mean is `cmi`. -/
def point (σ : SpinConfiguration 2) : ℝ :=
  score ν ((J ∪ P) ∪ Q) σ + score ν J σ - score ν (J ∪ P) σ - score ν (J ∪ Q) σ

/-- The sites of a planar set inside the zero-time layer. -/
def flat (A : Finset Sweep.Site) : Finset Site := A.image place

/-- Nearest neighbours in the cubic lattice. -/
def Adjacent (x y : Site) : Prop := ∃ i : Fin 3, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1

/-- One step in the closed upper half of the cube that avoids the read sites. -/
def Step (S : Finset Site) (x y : Site) : Prop :=
  (x ∈ box n ∧ 0 ≤ x 0 ∧ x ∉ S) ∧ (y ∈ box n ∧ 0 ≤ y 0 ∧ y ∉ S) ∧ Adjacent x y

/-- Every path in the closed upper half of the cube from `A` to `B` meets `Z` or `T`. -/
def Separates : Prop := ∀ a ∈ A, ∀ b ∈ B,
  ¬ Relation.ReflTransGen (Step n (flat Z ∪ T)) (place a) (place b)

/-- The zero-time layer is split into `Z`, `A` and `B`, and the last two are
separated in the upper half by `Z` together with the positive-time record `T`. -/
structure Cut : Prop where
  left : Disjoint Z A
  right : Disjoint Z B
  apart : Disjoint A B
  cover : Z ∪ A ∪ B = layer n
  inside : T ⊆ box n
  positive : ∀ t ∈ T, 0 < t 0
  separates : Separates n Z A B T

/-- Two classical informations bound the averaged entropy of the measured layer. -/
def Amplitude : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n Z A B T, Cut n Z A B T →
  record n Z A ≤ C * (1 + cmi (sample n) (flat Z) (flat A) (flat B) +
    cmi (sample n) (flat Z) (flat A ∪ flat B) T)

/-- Positive part of the logarithm of the joint amplitude. -/
def excess (σ : SpinConfiguration 2) : ℝ :=
  max 0 (point (sample n) (flat Z) (flat A) (flat B) σ / 2 +
    point (sample n) (flat Z) (flat A ∪ flat B) T σ)

/-- With one more moment of the logarithm, small end-to-end information
makes the averaged entropy small. -/
def Small : Prop := ∀ p : ℝ, 1 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ n Z A B T, Cut n Z A B T →
  ∀ K : ℝ, 0 ≤ K → (∫ σ, excess n Z A B T σ ^ p ∂(sample n).toMeasure) ≤ K ^ p →
    record n Z A ≤ C * (1 + K) *
      min 1 (cmi (sample n) (flat Z) (flat A) (flat B)) ^ (1 - 1/p)

/-- Bounded cost of one block after reading part of finitely many Lipschitz sheets. -/
def Block : Prop := ∀ (k : ℕ) (b : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (n s : ℕ) (o : Site),
  1 ≤ s → move o (box (8*s)) ⊆ box n → ∀ J P Q : Finset Site, J ⊆ box n → Sheet.Covered k b J →
    P ⊆ move o (box s) → Q ⊆ box n → Disjoint Q (move o (box (2*s))) →
    Disjoint P J → Disjoint Q J → cmi (sample n) J P Q ≤ C

/-- Rectangles and disks after an arbitrary record of angles, uniformly in the cube. -/
def Rectangle : Prop := ∃ C d : ℝ, 0 ≤ C ∧ 0 < d ∧
  ∀ᵐ ω ∂Sweep.law, Window.Pulse.Tube.Box.Bound layer record ω C d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior
end
