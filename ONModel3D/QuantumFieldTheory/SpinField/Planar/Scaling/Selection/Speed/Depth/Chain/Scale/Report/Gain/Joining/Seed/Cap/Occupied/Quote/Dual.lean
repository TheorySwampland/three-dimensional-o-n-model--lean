module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Paired

/-! Book both observations before selecting the high price without changing the primary width. -/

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

def supplement (sp : Spectrum Q Δ) (p z : Demand sp) : Demand sp :=
  fun t d u A => max (p t d u A) (extra t.gain t.book Q Δ (z t d u A))

abbrev dual (sp : Spectrum Q Δ) (p z : Demand sp) : Calibration.Parent.Seed.Orbit.Quote sp :=
  issue sp (supplement sp p z)

theorem both (p z : Demand sp) (hc : C₀ = (a.bid (dual sp p z)).cost) (hL : 4096 ≤ L)
    (hz : 0 < z a.t B.d B.u U) :
    ∃ m : Model a.t.frame, m.cost ≤ B.X.F.cost ∧
      Ready a.t.gain a.t.book Q Δ (p a.t B.d B.u U)
        (innerProtection L w) (a.bid (issue sp p)).width m ∧
      64*m.guard*a.t.frame.period = U ∧
      Ready a.t.gain a.t.book Q Δ (p a.t B.d B.u U) (innerProtection L w)
        (thin a.t.frame a.t.book (z a.t B.d B.u U))
        (trim a.t.gain a.t.book (z a.t B.d B.u U) m) ∧
      32^3 * (trim a.t.gain a.t.book (z a.t B.d B.u U) m).loss ≤ z a.t B.d B.u U ∧
      (thin a.t.frame a.t.book (z a.t B.d B.u U)).val +
        (trim a.t.gain a.t.book (z a.t B.d B.u U) m).loss ≤ z a.t B.d B.u U := by
  obtain ⟨m,hm,hr,hu⟩ := paired a (supplement sp p z) hc hL
  exact ⟨m,hm,primary hr,hu,second hr hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote
end
