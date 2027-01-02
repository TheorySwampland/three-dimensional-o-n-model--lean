module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Display

/-! The price and a positive upper width may be chosen after the original table and before its transport. The choice is the same for every later anchored copy. -/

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

structure Bid where
  cost : ℝ
  width : Wide
  positive : 0 < width.val

abbrev Quote (sp : Spectrum Q Δ) :=
  ∀ {n l r : ℕ} {P : ℝ} [FiniteDimensional ℝ (low Q Δ P)]
    {e : OrthonormalBasis (Fin n) ℝ (low Q Δ P)}
    {q : OrthonormalBasis (Fin l) ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {a b L : ℝ} {β j : ℕ} {c : Fin n → Label a b →₀ ℝ}
    {v : Fin n → Mobius.Table.Outside →₀ ℝ} {price : ℝ},
    Grade.Template sp e q y a b L β j c v price → ℝ → ℝ → ℝ → Bid

variable (B : Display hν S p₀ sp y M w L U C₀) (q : Quote sp)

def Display.bid : Bid := q B.t B.d B.u U

theorem Display.quoted (h : C₀ = (B.bid q).cost) :
    (B.bid q).cost ≤ B.X.F.cost := h.symm.trans_le B.funded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
end
