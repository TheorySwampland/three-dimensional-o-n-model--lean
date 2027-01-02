module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Direction.Choose
import Mathlib.Tactic.Linarith

/-! The positive word bounds hold for every coordinate and direction on one real interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Direction

open Filter Acceleration Network Network.Flow
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Menu (Column Signal)
open Acceleration.Bundle (Activity Sheet)
open Lag (Collar)
open scoped Classical Topology NNReal ENNReal

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u r H δ q C T σ P D : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m n j i b k : ℕ} {A : Type} [Fintype A]
    (X₀ : Supply κ Q Δ p d u η)
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    {B V : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : V → B) (curve : B → Table.Map X₀.F.Tone)
    (o : V → Operations X₀.F r H δ η θ C)

local notation "F₀" => Sheet Site (low Q Δ p)
local notation "E₀" => Activity X₀.F u r
local notation "I₀" => Unit × Option (Finset Site)
local notation "path" => fun (v : V) (t : ℝ) => curve (t • e v)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

variable {X₀ z g hp e curve o}

theorem controlled (Y : ∀ v, Panel X₀ z g (Euclidean.constant (o v))
    hp (fun t => curve (t • e v)) M P D)
    {K : ℝ} (hk : ∀ v, (Y v).costBound = K)
    (hr : ∀ᶠ t : ℝ in 𝓝 0, ∀ v, (Y v).branch.Reads t) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ v, (Y v).Controlled t := by
  let _ : CompleteSpace (low Q Δ p) := FiniteDimensional.completeSpace ℝ _
  have hu : Tendsto (fun t : ℝ => max T 0*(K*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:ℝ)).const_mul K).const_mul (max T 0)
  filter_upwards [hr,hu.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with t ht he v
  refine ⟨ht v,?_⟩
  intro m₀ c x w
  have hm : ‖(Y v).vector m₀ t c‖ ≤ K*‖t‖ := by
    rw [← hk v]
    exact (Y v).branch.input_le (ht v).disk _ _
  have hv := (tilt_bound X₀ z ((Y v).vector m₀ t c) x w).trans
    ((mul_le_mul (le_max_left T 0) hm (norm_nonneg _) (le_max_right _ _)).trans he)
  linarith only [(abs_le.mp hv).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Direction
end
