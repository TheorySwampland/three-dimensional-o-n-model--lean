module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Scalar

/-! Normal functionals are separated by the physical points. The
comparison is made at finite order, before taking any large depth. -/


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

open Letter.Period.Magnetic.Initial.Window (shrink shrink_point shrink_tested)
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic.Recovery.Full (tests tests_closed points)
open Calibration.High.Interpret (tested_raw)

theorem socket_mass (hx : x 0 = X.base) (hr : S.rate = X.m.a)
    (O : Family) (hO : Mark.Book.Remote X.F O) (w : E) (k : ℕ) :
    (trace hn ψ).take (fun z =>
      pairing X.h.fit.one X.h.upper η O X.o (x z) (shrink X.h k w)) =
    (trace hn ψ).take (fun z =>
      pairing X.h.fit.one X.h.upper η O X.o (x z) (X.arc k (x z) w)) := by
  let P := pairing X.h.fit.one X.h.upper η O X.o ∘ x
  have hP : AnalyticAt ℝ P 0 :=
    (pairing_analytic X.h.fit.one X.h.upper η O X.o _).comp S.analytic
  have hA := (X.arc_analytic k).comp_of_eq S.analytic hx
  refine pair_ext hn ψ (tests_closed X.F u) (point η) (points X.F u η)
    (a := fun z => (P z).comp (shrink X.h k))
    (b := fun z => (P z).comp (X.arc k (x z)))
    (analytic_comp hP analyticAt_const) (analytic_comp hP hA)
    (.of_forall fun z => ?_) (.of_forall fun z => ?_)
    (fun i => socket_point X S hx hr O hO i k) (analyticAt_const (v := w))
  · exact shrink_tested X.h k (readAt X.h.fit.one X.h.upper η O X.o (x z))
  · have hp : Tested (P z) := ⟨_,fun _ => rfl⟩
    exact tested_raw X.h X.o (x z) X.c (X.gram (x z))⁻¹ʳ k (P z) hp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
