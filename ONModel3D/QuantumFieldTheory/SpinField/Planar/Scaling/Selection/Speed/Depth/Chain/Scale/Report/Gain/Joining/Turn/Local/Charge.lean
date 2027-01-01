module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Taylor.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Discounted

/-! Fix the insertion jet at zero. Its own Taylor sum already evaluates the derivative coefficients at the real parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Filter Network Network.Flow Acceleration
open scoped Topology Classical
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Bundle (Sheet)
open Acceleration.Support (Space)
open Precision.Count (Connected)
open Acceleration.Euclidean (tilt Inputs Program)
open Precision.Seed Precision.Seed.Bare Precision.Seed.Bare.Rooted
open Acceleration.Menu (Column Signal)

variable {κ : Type} {η θ : Wide} {r u C : ℝ} {n : ℕ} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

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
    (J : A → (low Q Δ p) →L[ℝ] (Space X₀.F (r/2) r {0})) (U : A → (Space X₀.F (r/2) r {0})) (W : ℝ → A → (Space X₀.F (r/2) r {0})) (K₁ K₂ α : ℝ)

local notation "L" => allowance θ (K₁+K₂)
local notation "B" => X₀.F.ratio.val

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000


variable (w : Collar X₀.F u r (r*δ/10) a) (hd : Euclidean.BlockDepth X₀ w M m n C P D)
    (hD : Ready X₀ z w n P D)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (rows : ∀ᶠ t in 𝓝 (0:ℝ), Precision.Seed.Rows (Euclidean.source X₀ z g) (along J)
      (fun _ => U) (fun _ => W t) K₁ K₂ t)

open Acceleration.Start.Local (Coefficients majorant)
open Acceleration.Start.Local.Coefficients (Values)
open scoped NNReal
variable {b₀ T₀ v₀ c R : ℝ} {s₀ : ℝ≥0}
    (hw' : η.val < θ.val) (p₁ : Start.Local.Placement X₀.F (r*(1/2+δ)) r v₀ T₀ b₀)
    (hc : 1 ≤ c) {f : ℝ → Values X₀.F}

def Charged (M : ℕ) (P D : ℝ) (center : Acceleration.Taylor.Center f R s₀) : Prop :=
  let I := discounted hw' p₁ hc (center.values 0) H
  let trial := Euclidean.constant (I.system C L g.geometry.positive.le)
  ∃ Y : Panel X₀ z g trial hp curve M P D,
    ∀ α, ∀ᶠ t in 𝓝 (0:ℝ), TaggedAt X₀ z g hp I curve J U W K₁ K₂ α Y () t ∧
      ∀ N Z, StoppedAt X₀ z g hp I curve J U W K₁ K₂ α Y () N Z t

include hd hD h₀ ha rows in
theorem charge (center : Acceleration.Taylor.Center f R s₀) :
    Charged X₀ z g hp curve J U W K₁ K₂ hw' p₁ hc M P D center :=
  trajectory X₀ z g hp (discounted hw' p₁ hc (center.values 0) H)
    curve J U W K₁ K₂ w hd hD h₀ ha rows

include hd hD h₀ ha rows in
theorem analytic_charge (hf : AnalyticAt ℝ f 0) :
    ∃ R ≥ (1:ℝ), ∃ s₀ > (0:ℝ≥0), ∃ center : Acceleration.Taylor.Center f R s₀,
      Charged X₀ z g hp curve J U W K₁ K₂ hw' p₁ hc M P D center := by
  obtain ⟨R,hR,s₀,hs,⟨center⟩⟩ := Acceleration.Taylor.center f hf
  exact ⟨R,hR,s₀,hs,center,charge X₀ z g hp curve J U W K₁ K₂
    w hd hD h₀ ha rows hw' p₁ hc center⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
