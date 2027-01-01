module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Annihilate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Recut

/-! The selected high panel may retain many energies above three.
Recut the visible operator on that very panel at the cubic threshold. -/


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

theorem cubic_operator (s : Flow.Spectrum Q Δ) (hd : 3 < d)
    (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = X.base) :
    ∃ (R : ℕ → Values n E →L[ℝ] Values n E) (q : ℝ), q ∈ Set.Ioo (0:ℝ) (X.F.ratio.val^3)⁻¹ ∧
      ∃ C ≥ (0:ℝ), (∀ j, ‖R j‖ ≤ C*q^j) ∧ ∃ l : List ℝ,
        (∀ c ∈ l, (X.F.ratio.val^3)⁻¹ ≤ c) ∧
        kill l ((fun j => Recovery.apply (expand hn ψ (X.arc j ∘ x))) - R) = 0 := by
  obtain ⟨C,hC,hb⟩ := remainder_bound X hn ψ hx h₀
  obtain ⟨l,hl,hr⟩ := kill_low X hn ψ s hz hx h₀
  have hp := one_pos.trans X.large
  have hlt : X.F.ratio.val^3 < X.F.ratio.val^d := by
    simpa only [Real.rpow_ofNat] using Real.rpow_lt_rpow_of_exponent_lt X.large hd
  exact recut (inv_pos.mpr (Real.rpow_pos_of_pos hp _))
    (inv_lt_inv₀ (Real.rpow_pos_of_pos hp _) (pow_pos hp 3) |>.mpr hlt) hC hb
    (fun c hc => (Real.rpow_nonneg (inv_pos.mpr hp).le p).trans (hl c hc)) hr


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
