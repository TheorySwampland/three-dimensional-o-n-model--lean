module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Preserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Control

/-! Clip only the nonlinear source remainder. Both that remainder and the uncut linear source retain the rotation law on the selected cube. -/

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


open Network.Eliminate (bandTurn)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Letter.Period.Magnetic.Packing (Grid)
open Critical
variable {sp : Spectrum Q Δ} {ρ : Group3 →* Equiv.Perm A} (he : Equivariant sp X₀ z ρ)
    (ht : Transforms η (X₀.m.lift n))
local notation "τ" => bandTurn sp.system sp.orthogonal

include Y he ht

theorem seed_invariant (c : Inputs o) (ho : Seed.Symmetric (o.path c t))
    (N : ℕ) (v : Input) (hv : v ∈ covariantInput sp p) :
    localSeed X₀ z g o hp.one (c,some (box N)) t v ∈ covariantGraph X₀.F u r (q^2) η := by
  let P := covariantGraph X₀.F u r (q^2) η
  have hj : injection X₀ z v ∈ P := by
    have hm := (Y.spatial he ht).menu v hv
    change (Y.d₀.J v,0) ∈ P at hm
    rw [Y.menu] at hm
    exact hm
  have hi : seriesAt X₀ z g o hp.one c t v ∈ P := he.entry g _ ho hp.one t hv
  exact P.add_mem hj (clip_preserves N (P.sub_mem hi hj))

theorem covariant (h₀ : Y.Controlled t) (c : Inputs o) (ho : Seed.Symmetric (o.path c t))
    (hc : Transforms η (X₀.arc n (curve t))) (N : ℕ) (mask : ℕ → Bool) :
    Y.vector mask t (c,some (box N)) ∈ covariantInput sp p ∧
      ∀ j, Balanced η (q^2) (Y.array mask t (c,some (box N)) j) :=
  Y.branch.coordinate_sector h₀.1 (Y.spatial he ht) covariantGraph_closed
    (covariantInput_closed sp p) (c,some (box N)) (Y.seed_invariant he ht c ho N)
    (advance_spatial g hp curve t hc) mask

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
