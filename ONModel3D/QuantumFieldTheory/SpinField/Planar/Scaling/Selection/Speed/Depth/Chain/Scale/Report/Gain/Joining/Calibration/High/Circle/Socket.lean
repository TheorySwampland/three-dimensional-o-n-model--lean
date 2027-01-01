module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Charge

/-! All depths and all remote words use the same printed sheet. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Letter.Period.Magnetic Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Local.Link (Sheet trace)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open scoped Classical

open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n M : ℕ}
    {f : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι f M →ₐ[ℝ] RealJet n}
    {x : (ι → ℝ) → Table.Map X.F.Tone}
    (S : Sheet hn ψ X.h X.o x)

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

local notation "E" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "J" => Jet ℂ n

open Letter.Period.Magnetic.Initial.Window (shrink shrink_point)

theorem socket_point (hx : x 0 = X.base) (hr : S.rate = X.m.a)
    (O : Family) (hO : Mark.Book.Remote X.F O)
    (w : Slot.Local X.F u) (k : ℕ) :
    (trace hn ψ).take (fun z =>
      pairing X.h.fit.one X.h.upper η O X.o (x z) (shrink X.h k (point η w))) =
    (trace hn ψ).take (fun z =>
      pairing X.h.fit.one X.h.upper η O X.o (x z) (X.arc k (x z) (point η w))) := by
  simp only [shrink_point,pairing_point]
  exact (S.raw (S.outside O hO) w k).trans
    ((arc_state X S hx hr w k).read (S.outside O hO)).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
