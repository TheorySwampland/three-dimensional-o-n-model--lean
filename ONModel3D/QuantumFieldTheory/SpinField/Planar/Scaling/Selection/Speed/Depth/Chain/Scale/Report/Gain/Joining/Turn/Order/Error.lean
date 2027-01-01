module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Order.Within

/-! Recover the norm of the difference between the stopped and
infinite real arrays, with no dependence on the positions. -/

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

variable {t : ℝ}

variable {F₀ : Atlas X₀ z g o hp curve M P D} {N : ℕ} {c : Inputs o}

theorem Prefix.vector_error (h : F₀.Prefix c N t) :
    ‖F₀.vector (stop N) t c - F₀.vector full t c‖ ≤ F₀.costBound / 2^N := by
  let U := F₀.branch.curve.input
  let p := F₀.branch.curve
  refine (lp.norm_apply_le_norm ENNReal.top_ne_zero (U (stop N) t - U full t) c).trans ?_
  rw [← Scalar.embed_norm,map_sub]
  exact le_trans (le_of_eq (congrArg norm (congrArg₂ (· - ·)
    (p.recover h.control.1.disk (stop N)).1 (p.recover h.control.1.disk full).1)))
      (p.path.v_error h.control.1.disk N)

theorem Prefix.activity_error (h : F₀.Prefix c N t) {l : ℕ} (hl : l ≤ N) :
    ‖F₀.array (stop N) t c l - F₀.array full t c l‖ ≤
      4*Acceleration.price (P+1) F₀.cost*Acceleration.rate (B^(a+n)) D d^l / 2^(N-l) := by
  let U := F₀.branch.curve.activity
  let p := F₀.branch.curve
  refine (lp.norm_apply_le_norm ENNReal.top_ne_zero (U (stop N) t l - U full t l) c).trans ?_
  rw [← Scalar.embed_norm,map_sub]
  exact le_trans (le_of_eq (congrArg norm (congrArg₂ (· - ·)
    ((p.recover h.control.1.disk (stop N)).2 l) ((p.recover h.control.1.disk full).2 l))))
      (p.path.B_error h.control.1.disk hl)

end Atlas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
