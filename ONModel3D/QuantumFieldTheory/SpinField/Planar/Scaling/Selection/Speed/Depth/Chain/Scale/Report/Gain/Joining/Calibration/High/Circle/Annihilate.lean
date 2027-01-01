module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Slice

/-! The polynomial is chosen on the full jet-valued orbit. Every
external linear measurement can therefore be made afterwards. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Letter.Period.Magnetic Letter.Period.Magnetic.Recovery
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)

open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)


variable {ι : Type} [Fintype ι] [DecidableEq ι] {n M : ℕ}
    {f : ι → MvPowerSeries ι ℝ} (hn : n ≤ M) (ψ : QuotientRing ι f M →ₐ[ℝ] RealJet n)
    {x : (ι → ℝ) → Table.Map X.F.Tone}

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

local notation "E" => Mass X.F u
open Letter.Period.Magnetic.Recovery.Seed.Localized (kill)

theorem kill_low (s : Flow.Spectrum Q Δ) (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = X.base) :
    ∃ l : List ℝ, (∀ c ∈ l, (X.F.ratio.val⁻¹)^p ≤ c) ∧
      ∀ I : Values n E, kill l (fun j =>
        Recovery.apply (expand hn ψ (X.arc j ∘ x)) I - remainder X hn ψ x j I) = 0 := by
  obtain ⟨l,hl,h⟩ := common_roots X s n
  refine ⟨l,hl,fun I => ?_⟩
  simp_rw [split_jet X hn ψ hx h₀]
  exact h hz hn ψ x hx h₀
    (Recovery.apply (expand hn ψ (exit X ∘ x))) (Recovery.apply (expand hn ψ (entry X ∘ x)) I)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
