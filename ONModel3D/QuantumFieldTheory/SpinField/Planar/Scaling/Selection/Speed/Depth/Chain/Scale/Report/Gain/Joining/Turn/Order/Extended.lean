module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Taylor.Rotor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Long

/-! Use every sufficiently long terminal schedule with the very
same real readouts and rotations, independently of the zone. -/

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
local notation "path₀" => Acceleration.Taylor.pure hw' p₁ hc x C L g.geometry.positive.le
local notation "extra" => Acceleration.Taylor.mixed hw' p₁ hc x C L g.geometry.positive.le
local notation "core" => (fun t => discounted hw' p₁ hc (x.values t) H)

open Translation Reference Reflect.Readout Metric
variable [MeasurableSpace A]


open Recovery.Letter.Restart.Symmetry (Group3)

variable (ρ : Group3 →* Equiv.Perm A) (ok : ℝ → Prop)

variable {X₀ z g hp curve J U W K₁ K₂ hw' p₁ hc ρ ok}

theorem Trial.extend
    (h : Trial X₀ z g hp curve J U W K₁ K₂ hw' p₁ hc ρ ok M P D f) :
  ∃ R ≥ (1:ℝ), ∃ s₀ > (0:ℝ≥0), ∃ center : Acceleration.Taylor.Center f R s₀, ∀ α,
    let I := fun t => discounted hw' p₁ hc (center.values t) H
    let o := Acceleration.Taylor.pure hw' p₁ hc center C L g.geometry.positive.le
    (∀ K, MixedFamily X₀ z g hp curve J U W K₁ K₂ α hw' p₁ hc center M P D K) ∧
    ∃ Y : Atlas X₀ z g o hp curve M P D,
      (∀ᶠ t in 𝓝 (0:ℝ),
        TaggedAt X₀ z g hp (I t) curve J U W K₁ K₂ α Y () t ∧
        (∀ N, StoppedAt X₀ z g hp (I t) curve J U W K₁ K₂ α Y () N t) ∧
        (ok t → ∀ (base : ℕ → Letters (Word A m)) (zone : ℕ → Finset Site)
          (mask : ℕ → ℕ → Bool),
          Experiment.Rotating (fun N => Y.trial (base N) (zone N) () (mask N)) ρ t)) ∧
      ∃ δ₀ R₀, (∀ w, DifferentiableOn ℂ (Y.target () w) (ball 0 δ₀)) ∧
        ∀ (depth : ℕ → ℕ), (∀ᶠ N in atTop, N/4 ≤ depth N) →
        ∀ (base : ℕ → Letters (Word A m)) (zone : ℕ → Finset Site),
        (∀ᶠ N : ℕ in atTop, ∀ j, 8*j ≤ N → Translation.window j ⊆ zone N) →
        let T := fun N => Y.trial (base N) (zone N) () (stop (depth N))
        (∀ N, (T N).Disk δ₀ R₀) ∧ Weights T (Y.target ()) := by
  obtain ⟨R,hR,s₀,hs,center,he⟩ := h
  refine ⟨R,hR,s₀,hs,center,fun α => ?_⟩
  obtain ⟨hm,Y,hr,_⟩ := he α
  exact ⟨hm,Y,hr,Y.long_disk () (fun t =>
    (discounted hw' p₁ hc (center.values t) H).system_covariant C L g.geometry.positive.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
