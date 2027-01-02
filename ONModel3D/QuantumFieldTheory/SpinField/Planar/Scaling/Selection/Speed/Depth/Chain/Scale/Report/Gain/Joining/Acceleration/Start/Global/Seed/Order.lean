module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed.Portion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Polynomial

/-! The complete ordinary polynomial is the sum of the labelled initial graph measures, grouped by number of occupied cells. -/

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

def order (l : ℕ) : N W :=
  ∑ S ∈ powersetCard l (univ : Finset J), portion ht j g he hw r m S e x (y S)

theorem finite : Bound.polynomial (order ht j g he hw r m e x y) := by
  refine ⟨r.count m,fun l hl => ?_⟩
  rw [order,powersetCard_eq_empty.mpr (by simpa only [card_univ,Fintype.card_fin] using hl),
    sum_empty]

include hη hf hT hₛ in
theorem ordered :
    HasSum (fun l => N.eval _ (order ht j g he hw r m e x y l) T) (((c.instrument r sp.system.normalized).grid m).polynomial
  (normalizedLaw Q) (c.coordinates r m (a₁))) := by
  have hh := Atlas.Original.unmarked_sum X r m sp hη c (a₁) (L₀)
    (Grade.law_agrees _ _) (Grade.law_similar sp.system.geometry.conformal)
    (fun _ S => F₀ S sp hη)
    (fun S => Atlas.Original.represents X r m S sp hη (L₀) (Grade.law_agrees _ _))
  refine hh.congr_fun fun l => ?_
  rw [order,map_sum,_root_.sum_apply]
  exact sum_congr rfl fun S _ =>
    initial ht j g he hw r m hₛ S e b D hf T hT hη x (y S)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Seed
end
