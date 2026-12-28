module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Polynomial.Raw

/-! # A Gaussian sheet jointly with finite magnetic answers -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

abbrev Output := (White.Tag → Channel.Vector) × Signs.Draw

abbrev referenceLaw : Measure Output := White.noise.prod bits

def gaussian (X : ℝ) (D : Finset White.Tag) (z : White.Tag → Channel.Vector)
    (σ : Channel.Field) : ℝ :=
  Real.exp (∑ j ∈ D, White.entry X j (σ,z))

def raw (μ : Channel.State) (X : ℝ) (D : Finset White.Tag) (A : Finset Tag)
    (f : Channel.Field → ℝ) (a : ℝ) (p : Output) : ℝ :=
  (∫ σ, f σ * Signs.product A p.2 σ * gaussian X D p.1 σ ∂μ.toMeasure) - a

/-- For fixed lattice data, replace each Gaussian by `n` independent
linear answers at the same site. The first coordinate of a tag is private. -/
structure Copies (X : ℝ) (D : Finset White.Tag) (n : ℕ) where
  tag : (↥D × Fin n) ↪ Tag
  support : ∀ u, (tag u).2.1 = {u.1.val.1}
  amplitude : ∀ u, (tag u).2.2 = Real.sqrt (u.1.val.2 / X) / Real.sqrt n

def Copies.labels {X : ℝ} {D : Finset White.Tag} {n : ℕ} (c : Copies X D n) : Finset Tag :=
  univ.map c.tag

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
