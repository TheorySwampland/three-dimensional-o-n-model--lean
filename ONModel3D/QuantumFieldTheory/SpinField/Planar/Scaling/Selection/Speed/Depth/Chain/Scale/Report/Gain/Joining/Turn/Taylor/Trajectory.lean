module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Choose

/-! The centered kernels now vary analytically while all
letter assignments are read from the same real trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (tilt Inputs Program)
open Acceleration.Menu (Column Signal)

open Precision.Seed Precision.Seed.Bare Precision.Seed.Bare.Rooted
variable {κ : Type} {η θ : Wide} {r u C : ℝ} {n : ℕ} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "L₀" => low Q Δ p
local notation "E₀" => Space X₀.F (r/2) r {0}
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable {K : ℝ}
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K)
    (curve : ℝ → Table.Map X₀.F.Tone)
    (J : A → low Q Δ p →L[ℝ] Space X₀.F (r/2) r {0})
    (U : A → Space X₀.F (r/2) r {0}) (W : ℝ → A → Space X₀.F (r/2) r {0}) (K₁ K₂ α : ℝ)

local notation "L" => allowance θ (K₁+K₂)

local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 280000
set_option maxRecDepth 4096

open Acceleration.Start.Local (Coefficients majorant)
open Acceleration.Start.Local.Coefficients (Values)
open scoped NNReal

variable {b₀ T₀ v₀ c R : ℝ} {r₀ : ℝ≥0}
    (hw' : η.val < θ.val) (p₁ : Start.Local.Placement X₀.F (r*(1/2+δ)) r v₀ T₀ b₀)
    (hc : 1 ≤ c) {f : ℝ → Values X₀.F} (x : Acceleration.Taylor.Center f R r₀)
    (w : Collar X₀.F u r (r*δ/10) a) (hd : Euclidean.BlockDepth X₀ w M m n C P D)
    (hD : Draw.Prepared X₀ z w n P D)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (rows : ∀ᶠ t in 𝓝 (0:ℝ), Precision.Seed.Rows (Euclidean.source X₀ z g) (along J)
      (fun _ => U) (fun _ => W t) K₁ K₂ t)

local notation "trial" => Acceleration.Taylor.pure hw' p₁ hc x C L g.geometry.positive.le
local notation "extra" => Acceleration.Taylor.mixed hw' p₁ hc x C L g.geometry.positive.le
local notation "core" => (fun t => discounted hw' p₁ hc (x.values t) H)

include hd hD h₀ ha rows

theorem analytic_branch :
    ∃ Y : Atlas X₀ z g trial hp curve M P D,
      ∀ᶠ t in 𝓝 (0:ℝ), TaggedAt X₀ z g hp (core t) curve J U W K₁ K₂ α Y () t := by
  let sc := Acceleration.Taylor.pure_schedule hw' p₁ hc x C L g.geometry.positive.le
  obtain ⟨cv⟩ := Euclidean.Schedule.realizes X₀ z g trial hp.one sc
  obtain ⟨Y⟩ := Draw.choose_atlas X₀ z g trial hp curve w hd hD h₀ ha cv
  refine ⟨Y,?_⟩
  filter_upwards [labelled_branch X₀ z g hp curve J U W K₁ K₂ α w hd h₀ ha rows Y
    (majorant X₀.F T₀ b₀ r R)] with t ht
  exact ht () (core t) rfl

theorem analytic_contact (E : Rooted X₀.F (r*(1/2+δ)) r H η θ K) :
    ∃ Y : Atlas X₀ z g (extra E) hp curve M P D,
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ E' : Rooted X₀.F (r*(1/2+δ)) r H η θ K,
        TaggedAt X₀ z g hp ((core t).add E') curve J U W K₁ K₂ α Y E' t := by
  let sc := Acceleration.Taylor.mixed_schedule hw' p₁ hc x C L g.geometry.positive.le E
  obtain ⟨cv⟩ := Euclidean.Schedule.realizes X₀ z g (extra E) hp.one sc
  obtain ⟨Y⟩ := Draw.choose_atlas X₀ z g (extra E) hp curve w hd hD h₀ ha cv
  refine ⟨Y,?_⟩
  filter_upwards [labelled_branch X₀ z g hp curve J U W K₁ K₂ α w hd h₀ ha rows Y
    (majorant X₀.F T₀ b₀ r R + K)] with t ht E'
  exact ht E' ((core t).add E') rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
