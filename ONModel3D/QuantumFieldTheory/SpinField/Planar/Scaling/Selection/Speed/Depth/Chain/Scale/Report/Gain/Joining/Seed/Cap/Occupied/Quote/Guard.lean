module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Issue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Protect

/-! Specialize the quoted registration to the protection reserved by the transported display. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote

open Network Network.Flow
open Network.Eliminate (low Label)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Calibration.Parent.Seed.Orbit (Display Bid)
open Critical MeasureTheory NonGaussian
open Spherical.Projection.Registration (Model)
open scoped Classical

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2200000
set_option maxRecDepth 6144

variable {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {hν : IsFreeBoundaryState betaChi ν} {p₀ : RealTest}
    {w r M : ℕ} {L U C₀ : ℝ}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}


open Calibration.Parent.Seed.Orbit (innerProtection outerProtection inner_le protection_le outer_bound)

theorem register (B : Display hν S p₀ sp y M w L (outerProtection L w) C₀) (p : Demand sp)
    (hc : C₀ = (B.bid (issue sp p)).cost) (hL : 4096 ≤ L) :
    ∃ m : Model B.t.frame, m.cost ≤ B.X.F.cost ∧
      Ready B.t.gain B.t.book Q Δ (p B.t B.d B.u (outerProtection L w))
        (innerProtection L w) (B.bid (issue sp p)).width m ∧
      64*m.guard*B.t.frame.period = outerProtection L w := by
  have hu : B.t.frame.protect ≤ innerProtection L w := by
    rw [B.t.protect]
    exact inner_le hL w
  have hF := B.fit.weaken (hL.trans (inner_le hL w))
    ((protection_le hL w).trans (outer_bound hL w))
  obtain ⟨m,hq,hr⟩ := received B p hc _ hu hF
  exact ⟨m,hq,hr,by rw [hr.guard]; exact B.outer⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote
end
