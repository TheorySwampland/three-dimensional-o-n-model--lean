module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Atlas.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Reading

/-! Recover controlled physical readings from the selected analytic family. -/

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


theorem trajectory (ht : F₀.Controlled t) (i : Inputs o) :
    Trajectory X₀ z g (o.path i t) hp curve F₀.costBound (rate (B^(a+n)) D d) t
      (F₀.vector full t i) (F₀.array full t i) := by
  have h := F₀.branch.background ht.1 i
  exact ⟨F₀.branch.input_le ht.1.disk full i,F₀.branch.activity_le ht.1.disk full i,
    h.1,h.2,ht.2 full i⟩

theorem homogeneous (ht : F₀.Controlled t) (i : Inputs o) (hi : (o.path i t).Covariant)
    (m₀ : ℕ → Bool) :
    F₀.vector m₀ t i ∈ Bundle.flat Site L ∧
      ∀ j, F₀.array m₀ t i j ∈ Bundle.homogeneous X₀.F u r (q^2) :=
  F₀.branch.coordinate_sector ht.1 F₀.flat Bundle.homogeneous_closed Bundle.flat_closed i
    (seed_homogeneous X₀ z g (o.path i t) hi hp.one t)
    (Draw.advance_homogeneous X₀ g hp curve t) m₀

theorem tilt_eq (ht : F₀.Controlled t) (i : Inputs o) (hi : (o.path i t).Covariant)
    (m₀ : ℕ → Bool) (x : Site) (w : Word A m) :
    tilt X₀ z (F₀.vector m₀ t i) x w = tilt X₀ z (F₀.vector m₀ t i) 0 w := by
  rw [tilt,tilt,(F₀.homogeneous ht i hi m₀).1 x 0]

theorem actual (w : Collar X₀.F u r (r*δ/10) a) (hd : BlockDepth X₀ w M m n C P D)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), F₀.Controlled t ∧ ∀ i : Inputs o,
      Reading X₀ z g (o.path i t) curve (q := q) (n := n) t (F₀.vector full t i) (F₀.array full t i) := by
  filter_upwards [F₀.controlled,common_reading X₀ z g o.base hp curve F₀.cost_pos
    hd.budget.rate_pos.le hd.budget.short h₀ ha] with t ht hr
  exact ⟨ht,fun i => hr (o.path i t) (o.bound i t) _ _ (F₀.trajectory ht i)⟩

end Atlas

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
