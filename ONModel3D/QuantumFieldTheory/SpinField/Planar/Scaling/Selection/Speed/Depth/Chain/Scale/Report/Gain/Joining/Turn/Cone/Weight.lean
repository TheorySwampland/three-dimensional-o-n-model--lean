module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Cone.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Precision

/-! Every Taylor coefficient of the true finite price has exponential precision against the corresponding infinite-volume coefficient at all sites in the interior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel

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

variable {X₀ z g o hp curve}
variable (Y : Panel X₀ z g o hp curve M P D) {t : ℝ}
    {N ℓ : ℕ} {U : Finset Site}

open Acceleration.Order (graph points Located cone cone_mono)
open Acceleration.Euclidean (seriesAt_base)
open Reference Reflect.Readout Translation
open Experiment (reach)
open Atlas (probe probe_bound)
open Acceleration.Order (central reach_contains)
variable [MeasurableSpace A]
variable (c : Inputs o) (hc : ∀ t, (o.path c t).Covariant)
    (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0)
include hc h₀ ha

theorem cone_weights (base : ℕ → Letters (Word A m)) (k₀ : ℕ → ℕ) :
    let T₀ := fun N => Y.trial (base N) (box (Experiment.reach m N (k₀ N))) c (stop N)
    ∀ l, ∃ C₁ > (0:ℝ), ∃ c₁ > (0:ℝ), ∀ᶠ N : ℕ in atTop,
      ∀ x ∈ cone m N 0 0, ∀ w,
      |jet ((T₀ N).u x w) l - jet (Y.target c w) l| ≤ C₁ * Real.exp (-c₁*N) := by
  intro T₀
  let _ : CompleteSpace L := FiniteDimensional.completeSpace ℝ L
  refine Acceleration.Order.weights Y.branch (fun N => cone m N 0 0) T₀
    (fun N => (c,some (box (Experiment.reach m N (k₀ N))))) (c,none) (probe (z := z))
    (le_max_right T 0) (probe_bound (z := z))
    (origin (hp := hp)) (Multi.substitute_zero _ _ _) ?_ ?_ ?_
  · intro x w
    filter_upwards [Y.controlled] with t ht
    exact congrArg (z.Y.probe w) ((Y.homogeneous ht c (hc t) full).1 x 0)
  · filter_upwards [reach_contains g.geometry] with N hn x hx w
    exact Y.trial_at _ (hn (k₀ N) 0 (Nat.zero_le _) hx) _ _ w
  filter_upwards [reach_contains g.geometry] with N hn x hx
  have hb := Y.laws h₀ ha c (hn (k₀ N))
  refine ⟨region (X₀ := X₀) (r := r) m N q,?_,fun w y hy => congrArg (z.Y.probe w) (hy x hx)⟩
  exact ⟨fun i hi j hj => hb.read i hi j (by omega),fun i hi j hj => hb.insert i hi j (by omega),
    hb.menu,fun i hi j hj => hb.back i hi j (by omega),fun i hi j hj => hb.linear i hi j (by omega),
    hb.first,fun i hi j hj => hb.next i hi j (by omega)⟩

theorem weights (base : ℕ → Letters (Word A m)) (k₀ : ℕ → ℕ) :
    Weights (fun N => Y.trial (base N) (box (Experiment.reach m N (k₀ N))) c (stop N)) (Y.target c) := by
  intro l
  obtain ⟨C₁,hC₁,c₁,hc₁,he⟩ := Y.cone_weights c hc h₀ ha base k₀ l
  refine ⟨C₁,hC₁,c₁,hc₁,?_⟩
  filter_upwards [he] with N hn n hn' x hx
  exact hn x (central g.geometry hn' hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
