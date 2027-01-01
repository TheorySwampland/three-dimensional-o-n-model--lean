module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Annihilate

/-! A family of tests may replace the analytic operator by any
trajectory with the same tested readings at every depth. -/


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
open Letter.Period.Magnetic.Recovery.Seed.Localized (kill kill_map)

theorem tested_bound (s : Flow.Spectrum Q Δ) (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = X.base) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ j, ‖remainder X hn ψ x j‖ ≤ C * ((X.F.ratio.val^d)⁻¹)^j) ∧
    ∃ l : List ℝ, (∀ c ∈ l, (X.F.ratio.val⁻¹)^p ≤ c) ∧
      ∀ (I : Values n E) (w : ℕ → Values n E) (L : Values n E →L[ℝ] ℝ),
        (∀ j, L (w j) = L (Recovery.apply (expand hn ψ (X.arc j ∘ x)) I)) →
        kill l (fun j => L (w j - remainder X hn ψ x j I)) = 0 := by
  obtain ⟨C,hC,hb⟩ := remainder_bound X hn ψ hx h₀
  obtain ⟨l,hl,hr⟩ := kill_low X hn ψ s hz hx h₀
  refine ⟨C,hC,hb,l,hl,?_⟩
  intro I w L h
  have he : (fun j => L (w j - remainder X hn ψ x j I)) =
      fun j => L.toLinearMap (Recovery.apply (expand hn ψ (X.arc j ∘ x)) I -
        remainder X hn ψ x j I) := by
    funext j
    rw [ContinuousLinearMap.coe_coe,map_sub,map_sub,h]
  rw [he,kill_map,hr]
  funext j
  exact map_zero _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
