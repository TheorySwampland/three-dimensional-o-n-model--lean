module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Control

/-! Recover the unrestricted real trajectory as the none coordinate of the same family. -/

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

theorem trajectory (ht : Y.Controlled t) (i : Inputs o) :
    Trajectory X₀ z g (o.path i t) hp curve Y.costBound (rate (B^(a+n)) D d) t
      (Y.vector full t (i,none)) (Y.array full t (i,none)) := by
  have h := Y.branch.background ht.1 (i,none)
  refine ⟨Y.branch.input_le ht.1.disk full _,Y.branch.activity_le ht.1.disk full _,?_,
    h.2,ht.2 full _⟩
  exact h.1.trans (seed_none X₀ z g o hp.one i t _)

theorem tilt_eq (ht : Y.Controlled t) (i : Inputs o) (hi : (o.path i t).Covariant)
    (m₀ : ℕ → Bool) (x : Site) (w : Word A m) :
    tilt X₀ z (Y.vector m₀ t (i,none)) x w =
      tilt X₀ z (Y.vector m₀ t (i,none)) 0 w := by
  rw [tilt,tilt,(Y.homogeneous ht i hi m₀).1 x 0]

theorem actual (w : Collar X₀.F u r (r*δ/10) a) (hd : BlockDepth X₀ w M m n C P D)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Y.Controlled t ∧ ∀ i : Inputs o,
      Reading X₀ z g (o.path i t) curve (q := q) (n := n) t
        (Y.vector full t (i,none)) (Y.array full t (i,none)) := by
  filter_upwards [Y.controlled,common_reading X₀ z g o.base hp curve Y.cost_pos
    hd.budget.rate_pos.le hd.budget.short h₀ ha] with t ht hr
  exact ⟨ht,fun i => hr (o.path i t) (o.bound i t) _ _ (Y.trajectory ht i)⟩

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
