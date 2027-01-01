module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Target
import Mathlib.Tactic.Positivity

/-! Stopping a fixed homogeneous input is sufficient whenever
the exterior changes only the set of observed words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seed tilt source)
open scoped Topology

open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Bundle (Activity Sheet)
open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "E" => Mass X₀.F u
local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

open Precision.Count (Connected)
open Acceleration.Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Program X₀.F r H δ η θ C)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

local notation "Input" => Sheet Site L
local notation "Output" => Activity X₀.F u r

namespace Atlas

variable {X₀ z g o hp curve}

variable (F₀ : Atlas X₀ z g o hp curve M P D) {t : ℝ}

variable {N : ℕ} {W : Set Site}

open Reference Reflect.Readout Translation Metric
variable [MeasurableSpace A]

open Acceleration.Order (origin_eq read read_bound replace_target)

variable (c : Inputs o) (hc : ∀ t, (o.path c t).Covariant)
include hc

theorem same_target (base : Letters (Word A m)) {zone : Finset Site} {x : Site}
    (hx : x ∈ zone) (w : Word A m) :
    Set.EqOn ((F₀.trial base zone c full).u x w) (F₀.target c w) (Metric.ball 0 F₀.disk) := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  rw [F₀.trial_at base hx]
  apply origin_eq F₀.branch
  filter_upwards [F₀.controlled] with t ht
  exact congrArg (z.Y.probe w) ((F₀.homogeneous ht c (hc t) full).1 x 0)

theorem fixed_error (base : Letters (Word A m)) {zone : Finset Site} {x : Site}
    (hx : x ∈ zone) (w : Word A m) (N : ℕ) {t : ℂ} (ht : t ∈ Metric.ball 0 F₀.disk) :
    ‖(F₀.trial base zone c (stop N)).u x w t - F₀.target c w t‖ ≤
      2*max T 0*Acceleration.price (P+1) F₀.cost*(1/2)^N := by
  rw [← F₀.same_target c hc base hx w ht]
  exact F₀.tail_bound base zone c N x w ht

theorem fixed_weights (base : ℕ → Letters (Word A m)) (zone : ℕ → Finset Site)
    (hz : ∀ᶠ N : ℕ in atTop, ∀ n, 8*n ≤ N → Translation.window n ⊆ zone N) :
    Weights (fun N => F₀.trial (base N) (zone N) c (stop N)) (F₀.target c) := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  let hf := F₀.branch.curve.path
  have hp := (Acceleration.price_pos (P+1) F₀.branch.curve.path.patch.cost).le
  refine Approximation.precision F₀.branch.positive (mul_nonneg (le_max_right T 0) hp) ?_
  intro k
  filter_upwards [hz] with N hz n hn x hx w
  have hu := hz n hn hx
  have he := F₀.same_target c hc (base N) hu w
  rw [F₀.trial_at _ hu] at he ⊢
  let ℓ := read c (probe (z := z) x w)
  have hℓ : ‖ℓ‖ ≤ max T 0 := (read_bound _ _).trans (probe_bound _ _)
  have hh := mul_le_mul_of_nonneg_right hℓ hp
  refine ⟨_,_,hf.approximate ℓ (stop N) le_rfl hh,
    replace_target (hf.approximate ℓ full le_rfl hh) (hf.tilt_smooth _ full) he,?_⟩
  refine congrArg (fun f => jet f k) (funext fun t => ?_)
  let X := hf.process full
  have hm := Match.stop_full (X.curve t) (X.start t) (X.advance t) N
  exact congrArg ℓ (hm.iter (N/4) (by omega : 0+N/4 ≤ N)).start

end Atlas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
