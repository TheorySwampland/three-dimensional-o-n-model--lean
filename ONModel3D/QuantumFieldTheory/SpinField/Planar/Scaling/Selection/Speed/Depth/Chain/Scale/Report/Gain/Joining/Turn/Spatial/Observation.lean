module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Equivariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Selected

/-! On the invariant sector a covariant column supplies the original price and source identities without a further choice of section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow Critical
open Slot (Mass Local)
open Eliminate (low bandTurn)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry Acceleration
open Carrier.Spin (carryWord)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (sp : Spectrum Q Δ) (S : Calibration.High.Supply κ Q Δ p d u η)
    {m j i b k : ℕ} {C T : ℝ} {A : Type} [Fintype A]
    {s : Menu.Signal A S.F u Δ σ} {h : Slot.Room S.F u θ (S.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Menu.Column S s h hw r m j i b k C T)
    (ρ : Group3 →* Equiv.Perm A)

local notation "τ" => bandTurn sp.system sp.orthogonal
local notation "L" => low Q Δ p

open Grade.Fixed (includeBand)
open Letter.Packet.Field.Annulus.Symmetry (sector)
variable {sp S z ρ} (he : Equivariant sp S z ρ)
include he

theorem Equivariant.exact : Experiment.Price.Exact sp S s h hw z ρ := by
  intro g w x
  have hx : τ g (includeBand sp x) = includeBand sp x := Subtype.ext (x.property.2 g)
  simpa only [hx] using he.probe g w (includeBand sp x)

theorem Equivariant.paired : PairedSource sp S z := by
  intro x g
  have hx : τ g (includeBand sp x) = includeBand sp x := Subtype.ext (x.property.2 g)
  simpa only [hx] using he.source g (includeBand sp x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
