module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Bundle.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.First

/-! The mesh price alone determines both the assembled rate and the local
allowance. Neither depends on the choice of the insertion kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

open Filter Network Network.Flow
open scoped Topology Classical ENNReal NNReal
open Network.Eliminate (low)
open Calibration.High (Supply)
open Menu (Column Signal)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n : ℕ} {H δ C P D σ T q : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Cluster.Scheme X₀.F u r H δ m a)
    (o : Operations X₀.F r H δ η θ C)
    (hp : Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 850000

variable {o' : Operations X₀.F r H δ η θ C}

theorem seed_rate (hq : 1 ≤ q) (he : o'.bound = o.bound) :
    (seed X₀ z g o' hq).rate = (seed X₀ z g o hq).rate := by
  change q^2 * Bundle.rate o'.bound η θ = q^2 * Bundle.rate o.bound η θ
  rw [he]

theorem seed_radius (hq : 1 ≤ q) (he : o'.bound = o.bound) :
    ((seed X₀ z g o hq).cutoff : ℝ≥0∞) ≤ (seed X₀ z g o' hq).series.terms.radius := by
  have hh : (seed X₀ z g o' hq).cutoff = (seed X₀ z g o hq).cutoff :=
    Subtype.ext (congrArg Inv.inv (seed_rate X₀ z g o hq he))
  rw [← hh]
  exact Bundle.Expansion.cutoff_le _

theorem same_allowance (he : o'.bound = o.bound) : allowance X₀ o' = allowance X₀ o := by
  apply Subtype.ext
  change (Bundle.rate o'.bound η θ)⁻¹ = (Bundle.rate o.bound η θ)⁻¹
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
