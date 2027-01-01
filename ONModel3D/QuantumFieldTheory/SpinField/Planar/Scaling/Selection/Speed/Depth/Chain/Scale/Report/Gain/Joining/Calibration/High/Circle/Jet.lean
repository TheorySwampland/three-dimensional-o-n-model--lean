module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Diagonal

/-! A stationary quotient arc may contain nonzero higher terms
even when the constant radial action is diagonalizable. Repeat
each pass at most once per available coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Seed.Localized (diff kill kill_append kill_map)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Filter
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

open Letter.Period.Magnetic

variable {ι Y : Type} [Fintype ι] [DecidableEq ι] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {n M : ℕ} {f : ι → MvPowerSeries ι ℝ}

theorem kill_jet_orbit (hz : ∀ i, MvPowerSeries.constantCoeff (f i) = 0)
    (hn : n ≤ M) (ψ : QuotientRing ι f M →ₐ[ℝ] RealJet n)
    {T : (ι → ℝ) → X →L[ℝ] X} (hT : AnalyticAt ℝ T 0)
    {l : List ℝ} (hl : remove (T 0) l = 0)
    (L : Values n X →L[ℝ] Y) (x : Values n X) :
    kill (rounds l (n+1)) (fun k =>
      L ((Recovery.apply (expand hn ψ T) ^ k) x)) = 0 := by
  have he := remove_jet (Power.expand_base hz hn ψ hT) hl
  change kill _ (fun k => L.toLinearMap ((Recovery.apply (expand hn ψ T) ^ k) x)) = _
  rw [kill_map,removes _ he]
  funext k
  exact map_zero _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
