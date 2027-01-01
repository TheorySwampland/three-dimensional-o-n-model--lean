module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Extraction

/-! All coefficients of the remainder come from one bounded Laurent
kernel, before the depth is chosen. -/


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

def remainder (x : (ι → ℝ) → Table.Map X.F.Tone) (j : ℕ) :
    Values n E →L[ℝ] Values n E :=
  Recovery.apply (expand hn ψ (extract (X.F.ratio.val^d) j ∘ (boundary X ∘ x)))

theorem remainder_bound (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = X.base) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j, ‖remainder X hn ψ x j‖ ≤ C * ((X.F.ratio.val^d)⁻¹)^j := by
  have hγ : 0 < X.F.ratio.val^d := Real.rpow_pos_of_pos (one_pos.trans X.large) _
  exact Recovery.Seed.residual_bound hn ψ ((boundary_analytic X).comp_of_eq hx h₀)
    hγ (extract (X.F.ratio.val^d)) (extract_le hγ)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
