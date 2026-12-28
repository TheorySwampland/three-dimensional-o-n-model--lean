module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Source
public import Mathlib.Order.Filter.Curry

/-! Mixed pairings with one distant point field. The observation may
change on every lattice and its supremum need not stay bounded. The
common unit is the free first prediction at the observation radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}

/-- First exhaust the lattice, then remove the point width, finally
send the distance along the positive ray to infinity. -/
def limits (l : Filter ι) (m : Filter κ) : Filter (ℝ × κ × ι) :=
  (atTop : Filter ℝ).curry (m.curry l)

/-- The allowed observables in the distant pairing estimate. -/
def Probe (l : Filter ι) (N : ι → ℕ) (s : ℝ) (X : ι → Observable) : Prop :=
  ∀ᶠ j in l, IsBoundedObservable (X j) ∧
    DependsOn (X j) (box ⌊s * N j⌋₊ : Set Site) ∧ prediction (X j) ⌊s * N j⌋₊ ≤ 1

/-- The field in this integral does not include the prefactor at
infinity. The test is fixed before the width and the distant point. -/
def pairing (X : ι → Observable) (V : ℝ → κ → ι → Wall.Observable)
    (y : ℝ) (z : κ × ι) : ℝ :=
  ∫ σ, X z.2 σ * V y z.1 z.2 σ ∂vacuum

/-- Power decay of the limiting mixed pairing at every fixed physical
radius. The constants are common to all probes and all radii. -/
structure Decay (l : Filter ι) (m : Filter κ) (N : ι → ℕ)
    (V : ℝ → κ → ι → Wall.Observable) (d C L : ℝ) : Prop where
  positive : 0 < C
  bound : ∀ s : ℝ, 0 < s → ∀ X : ι → Observable, Probe l N s X →
    ∀ y : ℝ, 0 < y → L * s < y → ∃ F : ℝ,
      Tendsto (pairing X V y) (m.curry l) (𝓝 F) ∧ |F| ≤ C * s ^ d * y ^ (-(2 * d))

/-- The normalization is applied only after inserting the point at
the indicated positive distance. -/
def Represents (l : Filter ι) (m : Filter κ) (V : ℝ → κ → ι → Wall.Observable)
    (d : ℝ) (P : ℝ × κ × ι → Wall.Pair) : Prop :=
  ∀ᶠ z in limits l m, ∀ σ, (P z).Y σ = z.1 ^ (2 * d) * V z.1 z.2.1 z.2.2 σ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
