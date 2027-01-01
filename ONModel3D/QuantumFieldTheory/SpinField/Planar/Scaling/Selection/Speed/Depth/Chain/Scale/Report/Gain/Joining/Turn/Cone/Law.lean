module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Cone.Region

/-! The actual finite update obeys the comparison laws at all sites of the expanding interior. The derivative is taken on the common real arc. -/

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

theorem laws (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) (c : Inputs o)
    (hu : ∀ i ≤ 3*(N/4), cone m N i 0 ⊆ ↑U) :
    (region (X₀ := X₀) (r := r) m N q).Laws (3*(N/4)) (N/2) Y.operator
      (localSeed X₀ z g o hp.one (c,some U)) (localSeed X₀ z g o hp.one (c,none))
      (Draw.advance X₀ g hp curve) := by
  have ht := Bundle.prepare_analytic (r := r) (n := n) X₀ h₀ ha
  let T₀ := fun t => X₀.arc n (curve t)
  have hl := Y.located
  refine ⟨fun _ _ j _ => hl.read j _,fun _ _ j _ => hl.insert j _,
    fun _ _ => hl.menu _,fun _ _ j hj => hl.back j _ _ (fun _ => Acceleration.Order.parent hj),
    ?_,?_,?_⟩
  · intro l _ j hj x hx
    rw [← Y.branch.differential,← Y.branch.differential]
    exact Acceleration.Order.derivative (i := l) g hp T₀ ht hj x.1 x.2 hx
  · intro l hl'
    exact clipped_start (hp := hp) c (cone_mono (Nat.le_succ l)) (hu l hl'.le)
  intro l _ j hj
  exact Acceleration.Order.moving (i := l) g hp T₀ ht hj

theorem interior_laws (h₀ : curve 0 = X₀.base) (ha : AnalyticAt ℝ curve 0) (c : Inputs o) :
    ∀ᶠ N : ℕ in atTop, ∀ U : Finset Site, (∀ x : Site, ‖x‖ ≤ (width m:ℝ)^N/8 → x ∈ U) →
      (region (X₀ := X₀) (r := r) m N q).Laws (3*(N/4)) (N/2) Y.operator
        (localSeed X₀ z g o hp.one (c,some U)) (localSeed X₀ z g o hp.one (c,none))
        (Draw.advance X₀ g hp curve) := by
  filter_upwards [Acceleration.Order.within g.geometry] with N hn U hu
  exact Y.laws h₀ ha c (fun i hi x hx => hu x (hn i hi x hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
