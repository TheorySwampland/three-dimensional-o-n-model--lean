module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Transfer.Extent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Wall

/-! The two actual scalar grid readings before internal and cubic
projection, with their finite lattice support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical Filter StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Contact (innerRadius)

variable (d : Design)

def raw (b : Length.Band) (a : Spacing) (j : ℕ) : Part → Observable :=
  (Grid.Net.plan (Grid.Window.standard d.k d.hk) (XY.freeState b) (Grid.heights d.k d.height)
    d.k (span a j) (d.trim j)).scalars (XY.freeState b) (span a j) (d.trim j) ((d.k:ℝ)^3)

theorem step_raw (b : Length.Band) (a : Spacing) (j : ℕ) (i t : Fin 3) :
    d.step b a j i t = fun σ => Grid.tensor (d.raw b a j) σ i t :=
  rfl

theorem raw_local (b : Length.Band) (a : Spacing) (j : ℕ) (p : Part) :
    Continuous (d.raw b a j p) ∧
      DependsOn (d.raw b a j p) (box (Grid.Net.reach (span a j) (d.trim j)) : Set Site) := by
  let W := Grid.Window.standard d.k d.hk
  let H := Grid.heights d.k d.height
  let ℓ := span a j
  let M := d.trim j
  have hk : 1 ≤ (d.k:ℝ) := by linarith only [d.hk]
  obtain ⟨B,hB,h⟩ := valid W (XY.freeState b) H ℓ hk (d.trim_one j)
  exact plan_entry h one_pos hB (d.trim_one j) (by positivity : 0 < (d.k:ℝ)^3)
    (span_pos a j) (roots W (XY.freeState b) H ℓ hk (d.trim_one j)) p

def ScalarBounds (S : LatticeFamily) (K : Set (FieldLaw 2)) (U q γ : ℝ) : Prop :=
  ∀ᶠ j in atTop, ∀ Q ∈ K, ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
    Realization S b a z Q → ∀ᶠ k in atTop, ∀ c, ∀ n : ℕ,
      2*d.extent (a k) j ≤ n → n ≤ innerRadius (a k) 1 →
      Volume.prediction (b k) (d.raw (b k) (a k) (j+1) c - d.raw (b k) (a k) j c) n ≤
        U * ((span (a k) (j+1))⁻¹ ^ 3 * d.trim (j+1)^q) *
          ((d.extent (a k) j:ℝ)/n)^(3+γ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
