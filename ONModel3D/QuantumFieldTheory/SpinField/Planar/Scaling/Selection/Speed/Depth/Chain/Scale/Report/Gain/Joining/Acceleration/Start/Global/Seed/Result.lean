module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Order

/-! Read the actual normalized polynomial after reversing the same spherical operation with a registered terminal test. -/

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
set_option maxHeartbeats 2500000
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

open Coupling (mountedGraph)
open Equator.Rigid (normalizedKernel normalizedLaw)
variable {I Z : Type} (r : Atlas.Resolution) (m : ℕ) (hₛ : s = (128*K)⁻¹)
    (S : Finset (Fin (r.count m))) (e : Patch.Mesh M K (r.width m))
    (b : Mark.Book κ) (D : Module.End ℝ (κ → ℝ)) (hf : Fit F)
local notation "J" => Fin (r.count m)
local notation "Y" => Cell (r.width m)
local notation "a₀" => Atlas.number (r.width m)
local notation "σ₀" => 1/((r.width m):ℝ)
local notation "L₀" => Grade.law (normalizedKernel Q) Δ
local notation "W" => Surface.State I Z M (r.width m)
local notation "G₀" => (fun i : ↥S => mountedGraph j g e (a₀ (Subtype.val i)))
local notation "r₀" => (fun _ (w : Local X.F u) => ((s/j.a.val)^Δ)^(Sigma.fst (Subtype.val w)))
variable (T : Table.Map (Surface.State I Z M (r.width m)))
    (hT : ∀ w : Surface.State I Z M (r.width m), Surface.charge θ w * T w =
      w.2.val.value (Graph.chosen M.guard F.ratio.val w.2.val) b (Grade.law (normalizedKernel Q) Δ) D F)
    (hη : 0 < η.val)
    (x : Cell (r.width m) → low Q Δ p)

variable (y : Finset (Fin (r.count m)) → Activation.Label I Z)
local notation "F₀" => Atlas.Original.initialTable X r m
local notation "a₁" => argument j r m x

variable {B : ℝ} {h₀ : ℕ} {a : Wide} {K₀ : Kernel I Z M (r.width m)}
    {R : Reading I Z M (r.width m)} (h : Bound a θ h₀ B K₀)
    (hd : Natural a θ K₀) (hR : Scaled a θ R) (hv : Velocity a θ K₀ R)
    {t : ℝ} (ht' : |t| * Bound.rate B a θ < 1)
    {f : Table.Map (Surface.State I Z M (r.width m))}
    (hs' : HasSum (fun k => t^k • R a k) f)
    (ha : Summable fun k => ‖t^k • R a k‖)
local notation "P₂" => order ht j g he hw r m e x y

include hη hf hₛ hd hR hv ht' hs' ha

theorem reverse
    (hbase : ∀ w : W, Surface.charge θ w * R θ 0 w =
      w.2.val.value (Graph.chosen M.guard F.ratio.val w.2.val) b (Grade.law (normalizedKernel Q) Δ) D F) :
    N.eval _ (h.value (P₂) t) f = ((c.instrument r sp.system.normalized).grid m).polynomial
  (normalizedLaw Q) (c.coordinates r m (a₁)) := by
  have h₁ := h.polynomial_pair (P₂) t hd hR hv (Seed.finite ht j g he hw r m e x y)
    ht' hs' ha
  have h₂ := ordered (I := I) (Z := Z) ht j g he hw r m hₛ e b D hf (R θ 0) hbase hη x y
  exact h₁.unique h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
