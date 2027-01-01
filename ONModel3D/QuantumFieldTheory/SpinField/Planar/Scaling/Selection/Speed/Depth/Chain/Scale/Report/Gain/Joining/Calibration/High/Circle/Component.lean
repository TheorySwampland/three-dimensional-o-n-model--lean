module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Measure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Test

/-! The real linear functional used by the quotient comparison is
the same on each side of the physical renewal. -/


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

open Letter.Period.Magnetic.Initial.Window (shrink)

theorem socket_probe (hx : x 0 = X.base) (hr : S.rate = X.m.a)
    (O : Family) (hO : Mark.Book.Remote X.F O) (L : Module.Dual ℝ J)
    (I : Values n E) (k : ℕ) :
    let P := Recovery.probe (exteriorRead hn ψ X.h.fit.one X.h.upper η X.o x O) L
    P (Power.diagonal n (shrink X.h k) I) =
      P (Recovery.apply (expand hn ψ (X.arc k ∘ x)) I) := by
  intro P
  exact (Recovery.probe_apply _ _ _).trans ((congrArg L (socket_jet X S hx hr O hO I k)).trans
    (Recovery.probe_apply _ _ _).symm)

theorem read_probe (O : Family) (L : Module.Dual ℝ J) (I : Values n E)
    (ha : AnalyticAt ℝ x 0) :
    L (Recovery.Local.read I
      (Recovery.Local.exteriorTest hn ψ X.h.fit.one X.h.upper η X.o x O)) =
    Recovery.probe (exteriorRead hn ψ X.h.fit.one X.h.upper η X.o x O) L I := by
  rw [Recovery.Local.read_exterior hn ψ X.h.fit.one X.h.upper η X.o ha,Recovery.probe_apply]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
