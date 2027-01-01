module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.CoordinateSector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Control the independently registered analytic trajectory at every stopping mask. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations seed_homogeneous)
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


def costBound : ℝ := Scalar.Common.size (P+1) F₀.cost

theorem cost_pos : 0 < F₀.costBound := F₀.branch.cost

def vector (m₀ : ℕ → Bool) (t : ℝ) (i : Inputs o) := F₀.branch.input m₀ t i

def array (m₀ : ℕ → Bool) (t : ℝ) (i : Inputs o) := F₀.branch.activity m₀ t i

def Controlled (t : ℝ) : Prop :=
  F₀.branch.Reads t ∧ ∀ m₀ (i : Inputs o) x w,
    1/2 ≤ tilt X₀ z (F₀.vector m₀ t i) x w

theorem controlled : ∀ᶠ t in 𝓝 (0:ℝ), F₀.Controlled t := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  let K := F₀.costBound
  have hu : Tendsto (fun t : ℝ => max T 0*(K*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:ℝ)).const_mul K).const_mul (max T 0)
  filter_upwards [F₀.branch.reads,hu.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with t ht he
  refine ⟨ht,fun m₀ i x w => ?_⟩
  have hm := F₀.branch.input_le ht.disk m₀ i
  have hv := (tilt_bound X₀ z (F₀.branch.input m₀ t i) x w).trans
    ((mul_le_mul (le_max_left T 0) hm (norm_nonneg _) (le_max_right _ _)).trans he)
  exact le_trans (by norm_num : (1:ℝ)/2 ≤ 1-1/2) (by
    change 1-1/2 ≤ tilt X₀ z (F₀.branch.input m₀ t i) x w
    linarith only [(abs_le.mp hv).1])

theorem stopped (ht : F₀.Controlled t) (i : Inputs o) (N : ℕ) :
    let v := F₀.vector (stop N) t i
    let Y := F₀.array (stop N) t i
    Y 0 = (seed X₀ z g (o.path i t) hp.one).series.run t v ∧
      (∀ j < N, Y (j+1) = Draw.advance X₀ g hp curve t (Y j)) ∧
      F₀.operator.Q N (Y N) = 0 := F₀.branch.stopped ht.1 i N

end Atlas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
