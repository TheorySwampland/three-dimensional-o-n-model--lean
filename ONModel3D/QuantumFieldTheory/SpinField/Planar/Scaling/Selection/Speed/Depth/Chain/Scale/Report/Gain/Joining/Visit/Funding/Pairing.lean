module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Quote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pair.Vacuum
import Mathlib.Tactic.Ring

/-! The low quotation and the actual high trial use the same labels and basis. The latter runs at the larger protection throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit

open Filter Network Network.Flow Acceleration
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Network.Flow.Slot (Mass scale)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open UniqueCFT.Report (Law)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Critical MeasureTheory NonGaussian Stress Reference
open scoped Classical Topology
open Precision.Seed.Bare.Rooted
open Precision.Seed.Bare.Rooted.Stable
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Gain.Ladder (tri width_tri)
open Letter.Packet.Field (Model)
open Letter.Period.Magnetic.Short.Free (Fields)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}

structure Pairing (B : Display hν S p₀ sp y M w U U C₀) (L : ℝ) where
  outer : U = outerProtection L w
  t : Grade.Template sp B.e B.q y (Mobius.Table.unit/4) (Mobius.Table.unit/2) L (3^w) B.j
    B.c B.v ((((3^w:ℕ):ℝ)^B.j)^B.d / (((3^w:ℕ):ℝ)^B.j)^3)
  fit : Fit {t.frame with protect := U}
  points : t.PointRows
  vacuum : t.VacuumRow
  strongVacuum : B.t.VacuumRow
  spacious : t.spacious
  book : B.t.book = t.book
  ends : B.t.frame.ends = t.frame.ends
  cost : B.t.frame.cost = t.frame.cost
  gain : B.t.gain.a = t.gain.a
  X : Supply (Fin B.n) Q Δ B.cutoff B.d B.u ⟨0,le_rfl,zero_le_one⟩
  J : Transport t.result.valid t.result.bound t.gain X

variable {B : Display hν S p₀ sp y M w U U C₀} (a : Pairing B L)

def Pairing.bid (q : Quote sp) : Bid := q a.t B.d B.u U

theorem Pairing.quoted (q : Quote sp) (h : C₀ = (a.bid q).cost) :
    (a.bid q).cost ≤ B.X.F.cost := h.symm.trans_le B.funded

theorem Pairing.guards :
    64 * (16 * (innerProtection L w * a.t.frame.period)) * a.t.frame.period = U := by
  rw [a.t.period,a.outer,innerProtection,outerProtection,protection]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
