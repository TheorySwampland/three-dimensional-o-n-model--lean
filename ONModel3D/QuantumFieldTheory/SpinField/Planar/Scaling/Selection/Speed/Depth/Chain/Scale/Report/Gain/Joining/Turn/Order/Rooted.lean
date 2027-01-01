module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Coherent

/-! Keep the actual input vector and all levels of the chosen
analytic trajectory when the centered kernels vary. -/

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

variable {o : Program X₀.F r H δ η θ C}
    (Y : Atlas X₀ z g o hp curve M P D)

def TaggedAt (i₀ : Euclidean.Inputs o) (t : ℝ) : Prop :=
  let op := I.system C L g.geometry.positive.le
  let v := Y.vector full t i₀
  let y := Y.array full t i₀
  Trajectory X₀ z g op hp curve Y.costBound (Acceleration.rate (B^(a+n)) D d) t v y ∧
  Reading X₀ z g op curve (q := q) (n := n) t v y ∧
  (∀ x, v x = v 0) ∧ (∀ x word, tilt X₀ z v x word = tilt X₀ z v 0 word) ∧
  (∀ l, y l ∈ Bundle.homogeneous X₀.F u r (q^2)) ∧
  Precision.Seed.Rows (Euclidean.source X₀ z g) (along J) (fun _ => U) (fun _ => W t) K₁ K₂ t ∧
  Labelled A g.room H (q^2) α
    (budget A (Start.factor op.bound (θ.val-η.val)) (max 1 Y.costBound) * ‖t‖) (y 0)
    (I.entries C L (Euclidean.source X₀ z g) J U (W t) t v)

theorem labelled_branch (w : Collar X₀.F u r (r*δ/10) a)
    (hd : Euclidean.BlockDepth X₀ w M m n C P D)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
    (rows : ∀ᶠ t in 𝓝 (0:ℝ), Precision.Seed.Rows (Euclidean.source X₀ z g) (along J)
      (fun _ => U) (fun _ => W t) K₁ K₂ t) (Y : Atlas X₀ z g o hp curve M P D)
    (K : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ (i : Euclidean.Inputs o) (I : Rooted X₀.F (r*(1/2+δ)) r H η θ K),
      o.path i t = I.system C L g.geometry.positive.le →
        TaggedAt X₀ z g hp I curve J U W K₁ K₂ α Y i t := by
  filter_upwards [Y.actual w hd h₀ ha,rows,
    Precision.Seed.small A (Start.factor o.base.bound (θ.val-η.val)) (max 1 Y.costBound) α]
    with t hy hr hs i I hi
  have ht := Y.trajectory hy.1 i
  have hd' := hy.2 i
  have hf : (o.path i t).Covariant := hi.symm ▸ I.system_covariant C L g.geometry.positive.le
  obtain ⟨hv,hb⟩ := Y.homogeneous hy.1 i hf full
  rw [← o.bound i t,hi] at hs
  rw [hi] at ht hd'
  have hp' : allowance θ (K₁+K₂) ≤ ceiling θ K C L := Precision.Seed.Bare.Rooted.reserve _ _ _ _
  refine ⟨ht,hd',fun x => hv x 0,Y.tilt_eq hy.1 i hf full,hb,hr,
    fun X hx => ?_,fun X hx => ?_,fun e hx hy => I.entries_slide _ _ _ J U (W t) t _
      (fun x => hv x 0) e hx hy⟩
  · have hu := activity_sum (I.paid C L X hx) hx.1 hp' hr hs ht.small (I.paid_located C L hx)
    exact (hd'.initial X hx).trans (congrArg (Bundle.extend X₀.F r g.room X) hu.symm)
  exact activity_bound (I.paid C L X hx) hx.1 hp' hr hs ht.small

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
