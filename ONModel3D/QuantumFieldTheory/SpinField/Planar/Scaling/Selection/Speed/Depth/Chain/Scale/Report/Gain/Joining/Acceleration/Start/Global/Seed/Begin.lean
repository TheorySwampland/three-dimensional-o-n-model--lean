module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Portion

/-! At zero physical parameter the support coefficient is exactly the product of the original columns. In particular the single-cell term has no normalization error. -/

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

open Spherical.Pressure
open Spherical.Pressure.Convolution.Raw.Surface (erase)
variable {I Z : Type} {a : Wide} (ha : M.loss ≤ a.val) (hh : a.val ≤ θ.val)
    (r : Atlas.Resolution) (m : ℕ) (hₛ : s = (128*K)⁻¹)
    (S : Finset (Fin (r.count m))) (e : Patch.Mesh M K (r.width m))
    (x : Cell (r.width m) → low Q Δ p) (y : Activation.Label I Z)

local notation "L₀" => Atlas.number (r.width m)
local notation "σ₀" => 1/((r.width m):ℝ)
local notation "Y₀" => (fun i : ↥S => Spherical.Projection.Carrier.total (Coupling.initial j g he e
  (L₀ (Subtype.val i)) Δ (x (L₀ (Subtype.val i)))))

include hh hₛ

theorem begin_product (hs : 0 < σ₀) (r₀ : ℝ) :
    Convolution.lift M hs r₀ (erase M (r.width m) a ha
      (lower a θ (portion ht j g he hw r m S e x y))) =
      ∏ i, Convolution.lift M hs r₀ (Y₀ i) := by
  exact (congrArg (Convolution.lift M hs r₀)
    (restore ht j g he hw ha hh r m hₛ S e x y)).trans (projected M (σ₀) hs r₀ (Y₀))

theorem begin_single (i : Fin (r.count m)) (hs : 0 < σ₀) (r₀ : ℝ) :
    Convolution.lift M hs r₀ (erase M (r.width m) a ha
      (lower a θ (portion ht j g he hw r m {i} e x y))) =
      Convolution.lift M hs r₀ (Spherical.Projection.Carrier.total (Coupling.initial j g he e (L₀ i) Δ (x (L₀ i)))) := by
  rw [begin_product ht j g he hw ha hh r m hₛ {i} e x y hs r₀]
  rw [Fintype.prod_unique]
  exact congrArg (fun l => Convolution.lift M hs r₀
    (Spherical.Projection.Carrier.total (Coupling.initial j g he e (L₀ l) Δ (x (L₀ l)))))
    (Finset.mem_singleton.mp (default : ↥({i} : Finset (Fin (r.count m)))).property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
