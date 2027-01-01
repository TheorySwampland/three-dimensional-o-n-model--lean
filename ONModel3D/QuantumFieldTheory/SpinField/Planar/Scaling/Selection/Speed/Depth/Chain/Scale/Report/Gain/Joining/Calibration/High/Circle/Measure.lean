module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Exterior

/-! Apply the normal comparison coefficient by coefficient to the
convolution defining a jet input. -/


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

theorem socket_jet (hx : x 0 = X.base) (hr : S.rate = X.m.a)
    (O : Family) (hO : Mark.Book.Remote X.F O) (I : Values n E) (k : ℕ) :
    let L := exteriorRead hn ψ X.h.fit.one X.h.upper η X.o x O
    Recovery.pair L (Power.diagonal n (shrink X.h k) I) =
      Recovery.pair L (Recovery.apply (expand hn ψ (X.arc k ∘ x)) I) := by
  intro L
  have hP := (pairing_analytic X.h.fit.one X.h.upper η O X.o _).comp S.analytic
  have ha := (X.arc_analytic k).comp_of_eq S.analytic hx
  have h := Full.probe_apply hn ψ hP
    (analyticAt_const (v := shrink X.h k)) I
  rw [expand_const,Power.apply_pure] at h
  refine h.trans (Eq.trans ?_ (Full.probe_apply hn ψ hP ha I).symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (· * basis n i) (socket_mass X S hx hr O hO (I i) k)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
