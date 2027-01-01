module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Mode
import Mathlib.Tactic.Positivity

/-! The common allowance gives the even physical transfer with its
actual vacuum subtraction in both coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Filter
open scoped Topology Classical
open Network Network.Flow
open Calibration.High (Supply)
open Network.Eliminate (low)
open Network.Flow.Slot (Mass dimension)
open QFTInfra.Foundation (Point)
open Tower Channel
open Footprint Registration
open Mark.Orbit (push)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Atlas (Cell)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u θ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)
    (sp : Spectrum Q Δ) (hp : 0 ≤ p)
    {F : Frame κ} {M : Model F} {μ₀ : ℝ}
    {kit : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X kit}
    (j : SeedPair M sp f μ₀) (ev : Coordinate.Even X)
    {n m b : ℕ} {R K H D c C k e σ : ℝ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val
local notation "Z" => Table.Map X.F.Tone
local notation "d₀" => Coordinate.graph X sp ev
local notation "a₀" => Channel.center X sp ev
local notation "o₀" => Channel.full X sp ev
local notation "a₁" => Channel.minus X sp ev
local notation "f₀" => Measured.positive X sp hp a₀ o₀ j
local notation "f₁" => Measured.magnetic X sp hp a₁ j
local notation "h₊" => (show (1:ℝ)^2 = 1 by norm_num)
local notation "h₋" => (show (-1:ℝ)^2 = 1 by norm_num)

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ε α γ : ℝ} {r : Cost k}
    (o : Projection.Section (Mass X.F u) W)
    (h : ε^2 = 1) (A : V →L[ℝ] low Q Δ p)
    (y : Tower.Course (Table.Map X.F.Tone) V W)

local notation "G" => N Graph
local notation "L" => Carrier.Common E

theorem positive_mode
    (hw : Allowance X sp hp j ev r θ (charge X sp ev M) K H b n v e)
    (hd : 3 ≤ d) :
    Mode X sp j ev o₀ h₊ (evenBand sp hp).push f₀ r K H 1 d b n v e := by
  refine ⟨by norm_num,hd,positive d₀,fun _ => rfl,radial_sign sp hp _ h₊,
    Measured.readable X sp hp j ev hw.proper,?_⟩
  obtain ⟨_,_,P,hP,hc,hf,he⟩ := hw.even
  refine ⟨P,hP,hf,fun l z D hD hb => ?_⟩
  rw [one_smul]
  have hs : ∀ x, ‖(d₀).spin x‖ = ‖x‖ := Coordinate.preserves
  obtain ⟨⟨i,q,ht⟩,hd'⟩ := background d₀ (blank M l) D hs
    ((a₀).insert (evenBand sp hp) X.m.S) (neg_blank M l) (blank_norm M l) hb
  have hh := he z (compress h₊ D) (compress_tracks h₊ D hD) i q
  erw [← hw.steps,ht] at hh
  exact ⟨hh.relax (by positivity) hc le_rfl,hd'⟩

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
