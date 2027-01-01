module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Sum

/-! Feed a vector of analytic germs back through the actual bottom
words. Their mark counts vanish, so all pricing agrees. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Letter.Period.Magnetic Letter.Period.Magnetic.Recovery
open Letter.Period.Magnetic.Recovery.Local.Link (Sheet trace)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open scoped Classical

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide}
    {n M : ℕ} {Z : ι → MvPowerSeries ι ℝ}
    {hn : n ≤ M} {ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {x : (ι → ℝ) → Table.Map F.Tone} {h : Room F u η γ}
    {S : Sheet hn ψ h o x}

local notation "E" => Mass F u
local notation "U" => (ι → ℝ)
local notation "J" => Jet ℂ n

set_option maxHeartbeats 1200000 in
theorem Track.emit (S : Sheet hn ψ h o x) (P : Slot.Placement F u)
    {v : (ι → ℝ) → κ → ℝ} (hv : AnalyticAt ℝ v 0) :
    Track S (fun z => P.column η (v z)) (S.chain.F (sampled (trace hn ψ) v)) := by
  change Track S _ (Mark.fill (Mark.column F J) _)
  simp only [Placement.column_apply,Mark.fill_apply]
  refine Track.sum _ fun i _ => ?_
  refine Track.scale (c := fun z => v z i) ?_ (Grid.index_analytic hv i)
  rw [Mark.column]
  refine Track.sum _ fun j _ => ?_
  have ha := (Track.point S (S.low j)).const (F.ends.right i j)
  rw [S.low_state] at ha
  rw [IsScalarTower.algebraMap_smul J]
  exact ha


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
