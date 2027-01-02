module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Widen

/-! The initial column in the stronger price has a uniform norm and reads all ordinary joint tests through the same mounted graph. -/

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

def column (δ : ℝ) : U →L[ℝ] N Graph :=
  (Reflected.side i).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Footprint.SeedPair.picture (j₁) (g₁) he (l₁) i₀ δ)

theorem column_total (δ : ℝ) (x : U) :
    Spherical.Projection.Carrier.total (Coupling.initial (j₁) (g₁) he (l₁) i δ x) = column ht j g he l i hw δ x :=
  Coupling.initial_total ..

def Reads (ht : M.loss ≤ θ.val) (j : SeedPair M sp c s) (g : Arm.Geometry M K)
    (he : K = 4*M.radius) (l : Patch.Mesh M K n) (i : Cell n)
    (hw : 32^3*θ.val ≤ j.θ.val) (δ : ℝ) : Prop :=
  ∀ (x : low Q Δ p) (L : Table.Map (Local X.F u)) (T : Table.Map Graph),
    (∀ w : Local X.F u, Plain w.val →
      N.eval _ (Slot.point η w) L =
        N.eval _ (((s/j.a.val)^δ)^w.val.1 •
          (model ht).raw (1/(n:ℝ)) (mountedGraph j g l i w)) T) →
    N.eval _ (c.injection δ ((Micro.action sp p j.scale).symm x)) L =
      N.eval _ (column ht j g he l i hw δ x) T

theorem columns :
    ∀ᶠ δ in 𝓝 Δ, ∀ (n : ℕ) (l : Patch.Mesh M K n) (i : Cell n),
      ‖column ht j g he l i hw δ‖ ≤ ‖j.sample Δ‖ + 1 ∧ Reads ht j g he l i hw δ := by
  filter_upwards [Footprint.SeedPair.uniform (j₁)] with δ hδ n l i
  obtain ⟨hc,hx⟩ := hδ K (g₁) he n (mesh ht l) (Orientation.choose i)
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_),?_⟩
  · change ‖Reflected.side i ((j₁).picture (g₁) he (mesh ht l) (Orientation.choose i) δ x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.le_of_opNorm_le _ hc _
  intro x L T h
  rw [← column_total ht j g he l i hw δ x]
  exact Coupling.initial_read (j₁) (g₁) he (mesh ht l) i x (hx x) L T h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
