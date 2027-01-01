module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Word

/-! Read the covariant low input on the true positive price table, at the rotated site and the rotated private word. -/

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

open Carrier.Spin (carryWord)
open Recovery.Letter.Restart.Symmetry (digit site_box)
open Reference (Letters)
variable [MeasurableSpace A]
include he ht

theorem price_turn (h₀ : Y.Controlled t) (c : Inputs o) (ho : Seed.Symmetric (o.path c t))
    (hc : Transforms η (X₀.arc n (curve t))) (base : Letters (Word A m)) (N : ℕ)
    (mask : ℕ → Bool) (σ : Group3) (x : ↥(box N)) (w : Word A m) :
    let T₀ := Y.trial base (box N) c mask
    T₀.u (digit σ.1 N x).val (carryWord ρ σ m w) t = T₀.u x.val w t := by
  have hv := (Y.covariant he ht h₀ c ho hc N mask).1
  dsimp only
  rw [Y.trial_real h₀ base (digit σ.1 N x).property,Y.trial_real h₀ base x.property]
  change (z.Y.probe (carryWord ρ σ m w) (Y.vector mask t (c,some (box N)) (site σ.1 x.val)):ℂ) = _
  rw [hv σ x.val,he.probe]

theorem inside (h₀ : Y.Controlled t) (c : Inputs o) (ho : Seed.Symmetric (o.path c t))
    (hc : Transforms η (X₀.arc n (curve t))) (base : ℕ → Letters (Word A m))
    (R : ℕ → ℕ) (mask : ℕ → ℕ → Bool) :
    let Z := fun N => Y.trial (base N) (box (R N)) c (mask N)
    ∀ σ : Group3, ∀ᶠ N in atTop, ∀ x : ↥(box (R N)), ∀ w,
      (1+(Z N).u (digit σ.1 (R N) x).val (carryWord ρ σ m w) t).re =
        (1+(Z N).u x.val w t).re := by
  intro Z σ
  exact .of_forall fun N x w => congrArg (fun z : ℂ => (1+z).re)
    (Y.price_turn he ht h₀ c ho hc (base N) (R N) (mask N) σ x w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
