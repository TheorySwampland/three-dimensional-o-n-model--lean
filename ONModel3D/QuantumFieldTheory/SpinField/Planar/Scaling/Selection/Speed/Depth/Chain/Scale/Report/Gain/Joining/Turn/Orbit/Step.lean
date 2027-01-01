module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Advance

/-! Apply the moving isolated replacement to a covariant field on the actual lattice. The full marked step preserves that sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn

open Network Network.Flow Acceleration
open Network.Eliminate (low bandTurn)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.High (Supply)
open Acceleration.Bundle (Activity Sheet)


open Calibration.Symmetry
open Precision.Count (Connected)
open Critical
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {sp : Spectrum Q Δ} {X₀ : Supply κ Q Δ p d u η}
    {a m : ℕ} {H δ q : ℝ}

variable (g : Cluster.Scheme X₀.F u r H δ m a) {n : ℕ}
    (hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone) (t : ℝ)

theorem advance_spatial (hc : Transforms η (X₀.arc n (curve t)))
    (x : Activity X₀.F u r) (hx : x ∈ covariantGraph X₀.F u r (q^2) η) :
    Draw.advance X₀ g hp curve t x ∈ covariantGraph X₀.F u r (q^2) η := by
  have hb : Balanced η (q^2) x := hx
  rw [Draw.advance,Multi.substitute,Bundle.prepare,Bundle.duplicate_apply]
  apply Seed.expansion
  intro l σ X Y e hn
  subst Y
  let y : Bundle.Pair X₀.F u r := (x,Bundle.repeatAlong id (X₀.arc n (curve t)) x.1)
  have hh : Corresponds η σ q y y :=
    ⟨fun X => hb σ X _ rfl,fun i => hc σ _ _ (hb.at_site σ i)⟩
  exact Draw.paired_coefficient g hh hp hn l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
