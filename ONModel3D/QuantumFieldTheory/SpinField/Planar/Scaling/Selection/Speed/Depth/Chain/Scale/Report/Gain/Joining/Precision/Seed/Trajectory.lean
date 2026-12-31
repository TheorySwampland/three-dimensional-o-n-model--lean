module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Activity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Exact

/-! Use the same centred kernels for the homogeneous trajectory and the
microscopic letter sum. The support price and the bound on all the
columns are fixed before choosing the parameter neighbourhood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (Trajectory Reading tilt)
open Acceleration.Menu (Column Signal)

namespace Bare.Rooted

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r : ℝ} [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    (X₀ : Supply κ Q Δ p d u η)
    {M a m n : ℕ} {H δ C P D σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Cluster.Scheme X₀.F u r H δ m a)

local notation "V" => Sheet Site (low Q Δ p)
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 140000 in
set_option maxHeartbeats 800000 in
theorem realize (w : Lag.Collar X₀.F u r (r*δ/10) a) (hd : Euclidean.BlockDepth X₀ w M m n C P D)
    (ι : Type) [Fintype ι] :
    ∀ᶠ q in atTop, ∃ hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q,
      ∀ (K K₁ K₂ α : ℝ) (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K)
        (curve : ℝ → Table.Map X₀.F.Tone), curve 0 = X₀.base → AnalyticAt ℝ curve 0 →
      let L := allowance θ (K₁ + K₂)
      let o := I.system C L g.geometry.positive.le
      ∃ R > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), ∃ v Y,
        Trajectory X₀ z g o hp curve R (Acceleration.rate (B^(a+n)) D d) t v Y ∧
        Reading X₀ z g o curve (q := q) (n := n) t v Y ∧
        (∀ x, v x = v 0) ∧ (∀ x word, tilt X₀ z v x word = tilt X₀ z v 0 word) ∧
        (∀ l, Y l ∈ Bundle.homogeneous X₀.F u r (q^2)) ∧
        ∀ (J : Site → ι → V →L[ℝ] Space X₀.F (r/2) r {0})
          (U W : Site → ι → Space X₀.F (r/2) r {0}),
          Rows (Euclidean.source X₀ z g) J U W K₁ K₂ t → ∀ X (hx : Connected H X),
          let f := activity (I.paid C L X hx) (Euclidean.source X₀ z g) J U W t v
          Bundle.view X₀.F u r (q^2) X (Y 0) = Bundle.extend X₀.F r g.room X (∑ c, f c) ∧
          Activity.size f * Real.exp (α * (X.card-1 : ℕ)) ≤
            budget ι (Start.factor o.bound (θ.val-η.val)) (max 1 R) * ‖t‖ := by
  filter_upwards [Euclidean.invariant X₀ z g w hd] with q hq
  obtain ⟨hp, hq⟩ := hq
  refine ⟨hp, ?_⟩
  intro K K₁ K₂ α I curve h₀ ha L o
  obtain ⟨R, hR, ht⟩ := hq o (I.system_covariant _ _ _) curve h₀ ha
  refine ⟨R, hR, ?_⟩
  filter_upwards [ht, small ι (Start.factor o.bound (θ.val-η.val)) (max 1 R) α] with t h₁ hs
  obtain ⟨v, Y, ht, hr, hv, he, hy⟩ := h₁
  refine ⟨v, Y, ht, hr, hv, he, hy, ?_⟩
  intro J U W rows X hx f
  have hb : allowance θ (K₁+K₂) ≤ ceiling θ K C L := reserve _ _ _ _
  refine ⟨?_, activity_bound (I.paid C L X hx) hx.1 hb rows hs ht.small⟩
  have hu := activity_sum (I.paid C L X hx) hx.1 hb rows hs ht.small (I.paid_located C L hx)
  exact (hr.initial X hx).trans (congrArg (Bundle.extend X₀.F r g.room X) hu.symm)

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
