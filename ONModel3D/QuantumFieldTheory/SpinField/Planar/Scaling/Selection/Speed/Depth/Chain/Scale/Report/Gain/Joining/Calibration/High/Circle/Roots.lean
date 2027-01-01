module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Modes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Analytic

/-! Choose the polynomial before taking either the initial jet
or the output functional. The roots only depend on the base and order. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Letter.Period.Magnetic Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Seed.Localized (kill)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)

open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)


set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096

theorem common_roots (s : Flow.Spectrum Q Δ) (n : ℕ) :
    ∃ l : List ℝ, (∀ c ∈ l, (X.F.ratio.val⁻¹)^p ≤ c) ∧
      ∀ {ι Y : Type} [Fintype ι] [DecidableEq ι]
        [NormedAddCommGroup Y] [NormedSpace ℝ Y]
        {M : ℕ} {f : ι → MvPowerSeries ι ℝ},
      (∀ i, MvPowerSeries.constantCoeff (f i) = 0) →
      ∀ (hn : n ≤ M) (ψ : QuotientRing ι f M →ₐ[ℝ] RealJet n)
        (x : (ι → ℝ) → Table.Map X.F.Tone), AnalyticAt ℝ x 0 → x 0 = X.base →
      ∀ (L : Values n (low Q Δ p) →L[ℝ] Y) (z : Values n (low Q Δ p)),
        kill l (fun j => L ((Recovery.apply (expand hn ψ (step X ∘ x)) ^ j) z)) = 0 := by
  obtain ⟨l,hl,he⟩ := low_spectrum X s
  refine ⟨rounds l (n+1),fun c hc => hl c (rounds_mem _ hc),?_⟩
  intro ι Y _ _ _ _ M f hz hn ψ x hx h₀ L z
  exact kill_jet_orbit hz hn ψ ((step_analytic X).comp_of_eq hx h₀)
    (by rw [Function.comp_apply,h₀]; exact he) L z


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
