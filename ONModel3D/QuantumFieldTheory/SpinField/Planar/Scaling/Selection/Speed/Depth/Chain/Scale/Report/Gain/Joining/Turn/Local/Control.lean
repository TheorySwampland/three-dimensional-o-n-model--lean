module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Physical
import Mathlib.Tactic.Linarith

/-! Uniform real estimates for all regions and stopping depths, with homogeneity on the unrestricted coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations seed_homogeneous)
open scoped Topology

open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass)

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

namespace Panel

variable {X₀ z g o hp curve}
variable (Y : Panel X₀ z g o hp curve M P D) {t : ℝ}

theorem cost_pos : 0 < Y.costBound := Y.branch.cost

theorem controlled : ∀ᶠ t in 𝓝 (0:ℝ), Y.Controlled t := by
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  have hu : Tendsto (fun t : ℝ => max T 0*(Y.costBound*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:ℝ)).const_mul Y.costBound).const_mul (max T 0)
  filter_upwards [Y.branch.reads,hu.eventually_le_const (by norm_num : (0:ℝ) < 1/2)]
    with t ht he
  refine ⟨ht,?_⟩
  intro m₀ c x w
  have hm := Y.branch.input_le ht.disk m₀ c
  have hv := (tilt_bound X₀ z (Y.branch.input m₀ t c) x w).trans
    ((mul_le_mul (le_max_left T 0) hm (norm_nonneg _) (le_max_right _ _)).trans he)
  change 1/2 ≤ tilt X₀ z (Y.branch.input m₀ t c) x w
  linarith only [(abs_le.mp hv).1]

theorem stopped (ht : Y.Controlled t) (c : Inputs o × Option (Finset Site)) (N : ℕ) :
    let v := Y.vector (stop N) t c
    let y := Y.array (stop N) t c
    y 0 = localSeed X₀ z g o hp.one c t v ∧
      (∀ j < N, y (j+1) = Draw.advance X₀ g hp curve t (y j)) ∧
      Y.operator.Q N (y N) = 0 := Y.branch.stopped ht.1 c N

theorem homogeneous (ht : Y.Controlled t) (c : Inputs o) (hi : (o.path c t).Covariant)
    (m₀ : ℕ → Bool) :
    Y.vector m₀ t (c,none) ∈ Bundle.flat Site L ∧
      ∀ j, Y.array m₀ t (c,none) j ∈ Bundle.homogeneous X₀.F u r (q^2) := by
  refine Y.branch.coordinate_sector ht.1 Y.flat Bundle.homogeneous_closed Bundle.flat_closed
    (c,none) ?_ (Draw.advance_homogeneous X₀ g hp curve t) m₀
  intro v₀ hv
  rw [seed_none]
  exact seed_homogeneous X₀ z g (o.path c t) hi hp.one t _ hv

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
