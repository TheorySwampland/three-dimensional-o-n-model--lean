module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Price

/-! The two support readings are taken before the choice of the open filling
and its receiver. Only their inverse speed enters the resulting bill. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Filter MeasureTheory Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Latitude (widths)
open Strong.Hinge (arc zone Display Paid Priced Average)
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def Ready (K : ℝ) (κ : ℝ → ℝ) :=
  ContinuousOn κ widths ∧ ∀ r ∈ widths, κ r ∈ zone ∧
    ∀ s ∈ widths, |r-s| ≤ K*|κ r-κ s|

structure Patch (M : Set ℂ → VonNeumannAlgebra H) (a u : ℝ)
    (X Z F : Set ℂ) (f : Biarc.Frame) : Prop where
  bounded : Bornology.IsBounded F
  opened : IsOpen F
  seam : Cell.Seam M (frontier F)
  apart : Disjoint F Z
  anchor : -(3/4:ℝ) ≤ f.base 0
  room : f.disk (a/10^30) ⊆ F
  agrees : X ∩ F = arc f u ∩ F

def Controls (x : H) (M : Set ℂ → VonNeumannAlgebra H) (a u v : ℝ) (b : ℝ≥0∞) :=
  ∀ (X U Z : Set ℂ), IsOpen X → IsOpen U → IsOpen Z → Bornology.IsBounded Z →
    X ⊆ U → Cell.Seam M (frontier X) → Disjoint U Z →
    ∀ (F E : Set ℂ), Disjoint F E → ∀ f g : Biarc.Frame,
    Patch M a u X Z F f → Patch M a v X Z E g →
    U \ closure X ⊆ f.disk (a^8) ∪ g.disk (a^8) →
    chargeAt x (M X) (M U) (M Z) ≤ b

def Price (x : H) (M : Set ℂ → VonNeumannAlgebra H) (a K C : ℝ) :=
  ∀ κ κ' : ℝ → ℝ, Ready K κ → Ready K κ' →
    ∃ e : ℝ → ℝ≥0∞, Bound (C*a^5) e ∧
      ∀ᵐ r : ℝ ∂volume.restrict widths, Controls x M a (κ r) (κ' r) (e r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
