module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Coupled

/-! Use the price of the original analytic registration to pay the actual strengthened observation. -/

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

variable {B : Display hν S p₀ sp y M w U U C₀}
    (a : Calibration.Parent.Seed.Orbit.Pairing B L)

theorem paired (p : Demand sp) (hc : C₀ = (a.bid (issue sp p)).cost) (hL : 4096 ≤ L) :
    ∃ m : Model a.t.frame, m.cost ≤ B.X.F.cost ∧
      Ready a.t.gain a.t.book Q Δ (p a.t B.d B.u U)
        (innerProtection L w) (a.bid (issue sp p)).width m ∧
      64*m.guard*a.t.frame.period = U := by
  obtain ⟨ha,hf⟩ := fitted a hL
  have hl : 6 ≤ a.t.frame.long := by rw [a.t.long]; exact B.long
  obtain ⟨m,hm,hr⟩ := install a.t.gain a.t.book Q Δ (p a.t B.d B.u U)
    (innerProtection L w) a.t.result.valid.fit ha hf hl
  exact ⟨m,hm.trans_le (a.quoted (issue sp p) hc),hr,(opposite a (p := p) hr).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote
end
