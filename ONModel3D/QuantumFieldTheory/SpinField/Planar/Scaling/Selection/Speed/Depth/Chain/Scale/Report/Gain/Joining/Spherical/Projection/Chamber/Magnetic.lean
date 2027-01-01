module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Mode
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The normalized magnetic derivative acts between the genuine odd
fibers. Its one scalar multiplier stays at most one on measured samples. -/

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

abbrev oddInput := (First.off sp hp).push.comp (First.small sp hp).push

theorem magnetic_mode
    (hw : Allowance X sp hp j ev r θ (charge X sp ev M) K H b n v e)
    (hθ : 0 ≤ θ) (hδ : dimension X.o η v ≤ 2) :
    Mode X sp j ev a₁ h₋ (oddInput sp hp) f₁ r K H (Channel.factor X n v)
      (3+4*θ) b n v e := by
  have ht : |Channel.factor X n v| ≤ 1 := by
    rw [abs_of_pos (Channel.positive X n v),Channel.factor]
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ X.F.ratio_ge) (by linarith)
  refine ⟨ht,by linarith,negative d₀,fun _ => rfl,fun x => radial_sign sp hp _ h₋ x.val,
    Measured.magnetic_read X sp hp j ev hw.proper,?_⟩
  obtain ⟨_,_,P,hP,hc,hf,he⟩ := hw.odd
  refine ⟨P,hP,hf,fun l z D hD hb => ?_⟩
  have hs : ∀ x, ‖(d₀).spin x‖ = ‖x‖ := Coordinate.preserves
  obtain ⟨⟨i,q,hq⟩,hd'⟩ := magnetic d₀ (blank M l) D hs
    (Real.exp M.loss) (First.graphInsert sp hp X a₁) hb
  have hh := he z (compress h₋ D) (compress_tracks h₋ D hD) i q
  erw [← hw.steps,hq] at hh
  exact ⟨hh.relax (by positivity) hc le_rfl,scaled_blind hd' _⟩

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
