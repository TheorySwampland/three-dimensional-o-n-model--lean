module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Bound

/-! First fix the decay constant and a single real polynomial.
The external test, real component and input jet are arbitrary. -/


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
open Letter.Period.Magnetic.Recovery.Seed.Localized (kill)

theorem reading_bound (s : Flow.Spectrum Q Δ) (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hx : x 0 = X.base) (hr : S.rate = X.m.a) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ j, ‖remainder X hn ψ x j‖ ≤ C * ((X.F.ratio.val^d)⁻¹)^j) ∧
    ∃ l : List ℝ, (∀ c ∈ l, (X.F.ratio.val⁻¹)^p ≤ c) ∧
      ∀ (I : Values n E) (O : Family), Mark.Book.Remote X.F O →
      ∀ L : Module.Dual ℝ J, kill l (fun j => L (Recovery.Local.read
        ((fun i => shrink X.h j (I i)) - remainder X hn ψ x j I)
        (Recovery.Local.exteriorTest hn ψ X.h.fit.one X.h.upper η X.o x O))) = 0 := by
  obtain ⟨C,hC,hb,l,hl,hh⟩ := tested_bound X hn ψ s hz S.analytic hx
  refine ⟨C,hC,hb,l,hl,?_⟩
  intro I O hO L
  simp_rw [read_probe X O L _ S.analytic]
  exact hh I (fun k => Power.diagonal n (shrink X.h k) I)
    (Recovery.probe (exteriorRead hn ψ X.h.fit.one X.h.upper η X.o x O) L)
    (socket_probe X S hx hr O hO L I)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
