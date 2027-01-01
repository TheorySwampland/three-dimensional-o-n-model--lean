module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Template

/-! Keep the physical point normalization and its averaged linear
realization available at every cutoff of the stationary diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical

open Critical Network Network.Flow
open Network.Eliminate (Label low averaged realize)
open Equator.Rigid (normalizedKernel)
open Mobius.Table.Power.Annular (kit)
open Coordinate (read synth dual)
open ContinuousLinearMap (adjoint)

variable {κ : Type} [Fintype κ]

structure Boundary (Q : FieldLaw 2) (Δ : ℝ) (F : Network.Flow.Frame κ)
    (N : Tuning κ) (V : Family → ℝ) (b : Mark.Book κ) where
  base : b.base = Δ
  spectrum : Network.Flow.Spectrum Q Δ
  cutoff : ℝ
  [finite : FiniteDimensional ℝ (low Q Δ cutoff)]
  basis : OrthonormalBasis κ ℝ (low Q Δ cutoff)
  left : ∃ c : κ → Label b.lo b.hi →₀ ℝ,
    b.left = averaged spectrum.system spectrum.orthogonal basis c
  right : ∃ d : κ → Mobius.Table.Outside →₀ ℝ,
    b.right = averaged spectrum.system spectrum.orthogonal basis d
  normal : N.normal = Joint.Density.normal (read basis (adjoint (realize basis b.right Q Δ)))
  valid : Realization F N (normalizedKernel Q) Δ (kit basis b.left b.right)
    (synth basis (realize basis b.left Q Δ)) (read basis (adjoint (realize basis b.right Q Δ)))
    (dual basis (realize basis b.left Q Δ) (adjoint (realize basis b.right Q Δ)))
  control : Network.Flow.Control (radial (normalizedKernel Q) Δ F.ratio.val)
    (synth basis (realize basis b.left Q Δ)) (read basis (adjoint (realize basis b.right Q Δ)))
    (dual basis (realize basis b.left Q Δ) (adjoint (realize basis b.right Q Δ))) (F.ratio.val^3)
  reference_eq : V = reference (normalizedKernel Q) Δ (kit basis b.left b.right)
    F.protect F.ratio.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Physical
end
