module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Recalibrate

/-! The same transport to the compensated high sheet remains available with the physical point rows. -/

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
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High (Supply)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Reprice
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height (control bijective)
variable {Q : FieldLaw 2} {Δ A P a b : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {r β j : ℕ}

namespace Template

variable {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3)}
    {c₀ : κ → Label a b →₀ ℝ} {d₀ : κ → Outside →₀ ℝ} {v : ℝ}
    (p : Template s e u y a b A β j c₀ d₀ v)


def withPoint : Template s e u y a b A β j c₀ d₀ v :=
  {p with result := Joint.Density.graded p.result}

def PointRows : Prop := p.result.normal = (Joint.Density.graded p.result).normal

theorem withPoint_rows : p.withPoint.PointRows := rfl

variable {d l q : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ l)]
    {X : Supply κ Q Δ l d q η}

def movePoint (J : Transport p.result.valid p.result.bound p.gain X) :
    Transport p.withPoint.result.valid p.withPoint.result.bound p.withPoint.gain X :=
  ⟨J.move,J.initial,J.read,J.period,J.long,J.protect,J.ends,J.price⟩

end Template

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
