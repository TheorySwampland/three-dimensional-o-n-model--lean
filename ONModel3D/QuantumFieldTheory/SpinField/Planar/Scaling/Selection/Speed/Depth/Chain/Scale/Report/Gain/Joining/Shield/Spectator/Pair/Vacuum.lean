module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Template

/-! Record the vacuum row as evaluation of the actual exterior basis on the empty state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical NonGaussian Filter MeasureTheory
open Eliminate (Label low realize averaged)
open Equator.Rigid (normalizedKernel Measured)
open Letter.Packet.Field.Annulus.Symmetry (fixed sector fixedEigen)
open Mobius.Table (Outside)
open Mobius.Table.Power.Annular (kit)
open Coordinate (synth read dual)
open ContinuousLinearMap (adjoint)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (realize_frames)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height (Lift control)

variable {Q : FieldLaw 2} {Δ A P a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {r β j : ℕ}

namespace Template

variable {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ} {v : ℝ}
    (p : Template s e u y a b A β j c₀ d₀ v)

def VacuumRow : Prop := p.result.vacuum =
  read e (adjoint (realize e (averaged s.system s.orthogonal e d₀) Q Δ))
    (Mobius.Table.state (normalizedKernel Q) Δ 1)

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
