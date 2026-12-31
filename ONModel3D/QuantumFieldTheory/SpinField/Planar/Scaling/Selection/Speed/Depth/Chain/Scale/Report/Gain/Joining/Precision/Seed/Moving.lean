module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Moving

/-! Take the marked and unmarked radii together before choosing a particular
kernel or letter decomposition. The same trajectory is used by all tests. -/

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

local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}
local notation "B" => X₀.F.ratio.val

variable {q K : ℝ}

set_option synthInstance.maxHeartbeats 155000
set_option maxHeartbeats 900000

theorem moving (w : Lag.Collar X₀.F u r (r*δ/10) a) (hd : Euclidean.BlockDepth X₀ w M m n C P D) :
    ∀ᶠ q in atTop, ∃ hp : Cluster.Paid X₀.F η a m H ((B^(a+n))^(3-d)) q,
      ∀ (K K₁ K₂ α : ℝ) (curve : ℝ → Table.Map X₀.F.Tone),
        curve 0 = X₀.base → AnalyticAt ℝ curve 0 →
      ∃ R > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ),
        ∀ (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K) (J : A → L₀ →L[ℝ] E₀) (U W : A → E₀),
        Rows (Euclidean.source X₀ z g) (along J) (fun _ => U) (fun _ => W) K₁ K₂ t →
        RealizedAt X₀ z g D hp I curve J U W K₁ K₂ α R t := by
  filter_upwards [Euclidean.moving X₀ z g w hd] with q hq
  obtain ⟨hp,hq⟩ := hq
  refine ⟨hp,?_⟩
  intro K K₁ K₂ α curve h₀ ha
  let L := allowance θ (K₁+K₂)
  let B₀ := ceiling θ K C L
  obtain ⟨R,hR,ht⟩ := hq B₀ curve h₀ ha
  refine ⟨R,hR,?_⟩
  filter_upwards [ht,small A (Start.factor B₀ (θ.val-η.val)) (max 1 R) α]
    with t ht hs I J U W rows
  let o := I.system C L g.geometry.positive.le
  obtain ⟨v,Y,ht,hr,hv,he,hy⟩ := ht o rfl (I.system_covariant C L _)
  refine ⟨v,Y,ht,hr,hv,he,hy,rows,?_,?_,fun e hx hy =>
    I.entries_slide C L _ J U W t v hv e hx hy⟩
  · intro X hx
    have hu := activity_sum (I.paid C L X hx) hx.1 (reserve θ K C L) rows hs ht.small
      (I.paid_located C L hx)
    exact (hr.initial X hx).trans (congrArg (Bundle.extend X₀.F r g.room X) hu.symm)
  · exact fun X hx =>
      activity_bound (I.paid C L X hx) hx.1 (reserve θ K C L) rows hs ht.small

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
