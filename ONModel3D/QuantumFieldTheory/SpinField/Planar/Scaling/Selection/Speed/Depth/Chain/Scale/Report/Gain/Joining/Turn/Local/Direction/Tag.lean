module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Direction.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Panel.Direction

/-! Use the shared real prefix and the shared reading radius to recover the labelled and stopped trials without a second choice of scale. -/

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

open Acceleration.Support (Space)
open Precision.Seed Precision.Seed.Bare Precision.Seed.Bare.Rooted

variable {K : ℝ} (I : V → Rooted X₀.F (r*(1/2+δ)) r H η θ K)
    (J : A → (low Q Δ p) →L[ℝ] Space X₀.F (r/2) r {0})
    (U : A → Space X₀.F (r/2) r {0})
    (W : V → ℝ → A → Space X₀.F (r/2) r {0}) (K₁ K₂ : ℝ)

local notation "L" => allowance θ (K₁+K₂)
local notation "op" => fun v : V => Precision.Seed.Bare.Rooted.system (I v) C L g.geometry.positive.le
local notation "trial" => fun v : V => Euclidean.constant (op v)

theorem labelled (v : V) (t α : ℝ)
    (Y : Panel X₀ z g (trial v) hp (path v) M P D)
    (hc : Y.Controlled t)
    (hr : Draw.Reading X₀ z g (op v) (path v) (q := q) (n := n) t
      (Y.vector full t ((),none)) (Y.array full t ((),none)))
    (hrow : Precision.Seed.Rows (Euclidean.source X₀ z g) (along J)
      (fun _ => U) (fun _ => W v t) K₁ K₂ t)
    (hs : Precision.Seed.Small A (Start.factor (ceiling θ K C L) (θ.val-η.val))
      (max 1 Y.costBound) α t) :
    TaggedAt X₀ z g hp (I v) (path v) J U (W v) K₁ K₂ α Y () t := by
  have ht := Y.trajectory hc ()
  have hf := (I v).system_covariant C L g.geometry.positive.le
  obtain ⟨hv,hb⟩ := Y.homogeneous hc () hf full
  have hp' : L ≤ ceiling θ K C L := Precision.Seed.Bare.Rooted.reserve _ _ _ _
  refine ⟨ht,hr,fun x => hv x 0,Y.tilt_eq hc () hf full,hb,hrow,
    fun X hx => ?_,fun X hx => ?_,fun e hx hy => (I v).entries_slide _ _ _ J U (W v t) t _
      (fun x => hv x 0) e hx hy⟩
  · have hu := activity_sum ((I v).paid C L X hx) hx.1 hp' hrow hs ht.small
      ((I v).paid_located C L hx)
    exact (hr.initial X hx).trans (congrArg (Bundle.extend X₀.F r g.room X) hu.symm)
  exact activity_bound ((I v).paid C L X hx) hx.1 hp' hrow hs ht.small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Direction
end
