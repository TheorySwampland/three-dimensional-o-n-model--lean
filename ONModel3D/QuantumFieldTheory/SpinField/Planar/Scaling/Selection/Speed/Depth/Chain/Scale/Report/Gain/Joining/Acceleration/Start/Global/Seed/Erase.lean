module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Flatten
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Pool

/-! Removing the intermediate width and the auxiliary label from a whole initial support restores the original physical columns at the registered price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Projection.Registration
open Spherical.Projection.Registration.Arm (Anchor)
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Spherical.Projection.Footprint (realize SeedPair)
open Network.Flow.Slot (Mass Local)
open Mark (negative)
open Mark.Orbit (polarity push)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology
open Filter Finset

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {δ K u s : ℝ} {θ : Wide} (ht : M.loss ≤ θ.val)

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

open Network.Eliminate (low)
open Calibration.High (Supply)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {k : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X k} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c s) (g : Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Patch.Mesh M K n) (i : Cell n)
    (hw : 32^3*θ.val ≤ j.θ.val)
local notation "U" => low Q Δ p
local notation "σ" => 1/(n:ℝ)

open Coupling
local notation "j₁" => widen ht j hw
local notation "g₁" => geometry ht g
local notation "l₁" => mesh ht l
local notation "i₀" => Orientation.choose i

open Spherical.Pressure.Convolution.Raw.Surface (erase)
variable {I Z : Type} {a : Wide} (ha : M.loss ≤ a.val) (hh : a.val ≤ θ.val)
    (r : Atlas.Resolution) (m : ℕ) (hₛ : s = (128*K)⁻¹)
    (S : Finset (Fin (r.count m))) (e : Patch.Mesh M K (r.width m))
    (x : Cell (r.width m) → low Q Δ p) (y : Activation.Label I Z)

local notation "L₀" => Atlas.number (r.width m)
local notation "σ₀" => 1/((r.width m):ℝ)
local notation "X₀" => (fun i : ↥S => column ht j g he e (L₀ (Subtype.val i)) hw Δ (x (L₀ (Subtype.val i))))
local notation "Y₀" => (fun i : ↥S => Spherical.Projection.Carrier.total (Coupling.initial j g he e (L₀ (Subtype.val i)) Δ (x (L₀ (Subtype.val i)))))
local notation "G₀" => (fun i : ↥S => mountedGraph j g e (L₀ (Subtype.val i)))

include hh hₛ

theorem restore :
    flatten M (r.width m) y a θ ha (combine (model ht) (σ₀) ↥S (X₀)) =
      combine M (σ₀) ↥S (Y₀) := by
  apply N.ext
  intro T
  obtain ⟨P,hP⟩ := flatten_pulls M (r.width m) y (θ := θ) ha T
  change ∀ v, N.eval _ (flatten M (r.width m) y a θ ha v) T = N.eval _ v P at hP
  rw [hP]
  let U₁ := {w : Local X.F u // Plain w.val}
  refine replace_all (joint (model ht) (σ₀) P) (joint M (σ₀) T) (X₀) (Y₀)
    (fun i (w : U₁) => (model ht).raw (σ₀) (G₀ i (Subtype.val w)))
    (fun i w => M.raw (σ₀) (G₀ i (Subtype.val w)))
    (joint_tested (model ht) (σ₀) P) (joint_tested M (σ₀) T) ?_ ?_
  · intro i V R h
    exact returns ht j g he e (L₀ (Subtype.val i)) hw (x (L₀ (Subtype.val i))) V R
      (fun w hp => h ⟨w,hp⟩)
  intro v
  have hv := Coupling.Letter.pooled j r m hₛ g e S (fun i => (v i).val) he
    (fun i => (v i).property)
  rw [joint,joint,combine_atom,combine_atom,← hP,flatten_atom (r.width m) y ha hh ht hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
