module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Shell.Region

/-! A fixed number of successive pairs of pressure annuli, with a common
bound on each field profile. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell

open NonGaussian MeasureTheory
open Stress.Fixed.Gap

def Supply (ν : ProbabilityMeasure (SpinConfiguration 2)) (K k δ : ℝ)
    (Ω : Finset Site) (R : ℕ) : Prop :=
  Pressure.volume R ⊆ Ω ∧ ∃ w : Site → ℝ, Dose ν K k R w ∧ ∀ x, w x ≤ δ

def Stock (ν : ProbabilityMeasure (SpinConfiguration 2)) (K k δ : ℝ)
    (Ω : Finset Site) : ℕ → ℕ → Prop
  | _, 0 => True
  | R, n+1 => Supply ν K k δ Ω R ∧ Supply ν K k δ Ω (64*R) ∧ Stock ν K k δ Ω (1024*R) n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Barrier.Shell
end
