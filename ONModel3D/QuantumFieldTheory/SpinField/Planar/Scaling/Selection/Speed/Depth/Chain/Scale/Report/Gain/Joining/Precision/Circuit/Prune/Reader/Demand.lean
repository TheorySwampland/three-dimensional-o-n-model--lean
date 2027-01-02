module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Radius.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Quote.Issue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Chosen.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Stable.Width

/-! Choose the earlier rate from the template alone, before fixing the transportation cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial

open Critical MeasureTheory NonGaussian Network Network.Flow
open Network.Eliminate (low Label)
open Selection.Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Chain.Scale.Cap.Physical (CutWidths)
open Chain.Scale.Report.Gain.Joining
open Calibration.Parent.Seed.Orbit (preWeak)
open Seed.Cap.Occupied.Quote (Demand chosen)
open Radial.Magnetic.Word.Restore.Product (earlierRate earlierRate_pos earlierRate_small)
open scoped Classical

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 6144

variable {Q : FieldLaw 2} {Δ σ : ℝ} {sp : Flow.Spectrum Q Δ} {a₀ : ℕ}
    (ω : CutWidths a₀ σ) (G : Demand sp)

def templateRate (ω : CutWidths a₀ σ) (G : Demand sp) : Demand sp :=
  fun t d u U =>
    let η := preWeak t.frame (Seed.Cap.Occupied.Quote.chosen t.frame t.book) ω.outer σ
    if 0 < η then earlierRate |G t d u U| η t.frame.ratio.val else 1

variable {n l r : ℕ} {P : ℝ} [FiniteDimensional ℝ (low Q Δ P)]
    {e : OrthonormalBasis (Fin n) ℝ (low Q Δ P)}
    {q : OrthonormalBasis (Fin l) ℝ (sector sp.system sp.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {a b L : ℝ} {β j : ℕ} {c : Fin n → Label a b →₀ ℝ}
    {v : Fin n → Mobius.Table.Outside →₀ ℝ} {price : ℝ}
    (t : Grade.Template sp e q y a b L β j c v price) (d u U : ℝ)

local notation "η₀" => preWeak t.frame (Seed.Cap.Occupied.Quote.chosen t.frame t.book) ω.outer σ

theorem templateRate_pos : 0 < templateRate ω G t d u U := by
  change 0 < if 0 < η₀ then earlierRate |G t d u U| η₀ t.frame.ratio.val else 1
  split_ifs with h
  · exact earlierRate_pos (abs_nonneg _) h _
  · exact one_pos

theorem templateRate_small : templateRate ω G t d u U ≤ 1 := by
  change (if 0 < η₀ then earlierRate |G t d u U| η₀ t.frame.ratio.val else 1) ≤ 1
  split_ifs with h
  · exact earlierRate_small (abs_nonneg _) h _
  · exact le_rfl

theorem templateRate_eq {η : ℝ} (hη : 0 < η) (he : η = η₀) :
    templateRate ω G t d u U = earlierRate |G t d u U| η t.frame.ratio.val := by
  subst η
  exact ite_eq_left hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial
end
