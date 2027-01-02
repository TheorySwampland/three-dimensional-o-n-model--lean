module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Schedule

/-! Recover the actual pressure factor, a stride-independent point bound, and the initial state condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Measurement

open Filter
open scoped Topology Classical Ring
open Network Network.Flow
open Network.Eliminate (low Label averaged)
open Network.Flow.Slot (Mass dimension)
open Calibration.High (Supply)
open Mark (negative)
open Mark.Orbit (push)
open Critical (Spacing)
open Critical.Interaction (UnitTwoPoint)
open Atlas (Cell)
open Registration
open Registration.Arm (Anchor)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
open Equator.Rigid (normalizedKernel)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {F : Frame κ} {M : Model F} {K : ℝ} {s : Spacing}
    {n m b : ℕ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "G" => N Graph
local notation "W" => Carrier.Common E
local notation "S" => sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Patch.sizeFee F book θ C M

variable (w : Measurement X sp M K s t v m b)

variable (m₀ : Patch.Mesh M K n)
    (a : Patch.Outlet M K (X.m.a*X.F.ratio.val^3) (Patch.sizeFee F book θ C M) s n)
    (i : Cell (n*b)) (y : Carrier.Common (Mass X.F u))

local notation "L" => w.link m₀
local notation "P" => lookup X (w.outlet m₀)
local notation "P′" => lookup X a

include w in
theorem multiplier {u₀ : Pressure.Schedule} (ha : u₀.b = b) :
    Channel.factor X (m+1) v = u₀.u (3-t.δ) := by
  rw [Channel.factor,Pressure.Schedule.u,ha,w.steps,w.record.ratio,w.height]

theorem unit_one {C₀ D A₀ : ℝ}
    (hD : Coupling.price X S M K H s C₀ ≤ D) (hA : 0 ≤ A₀)
    (hd : 0 ≤ d) (hp : Patch.Prepared X M K H s m v C₀) :
    ‖w.forward m₀ a i‖ ≤ D * (Real.exp (M.toll A₀) * 2) := by
  simpa only [one_mul] using w.unit m₀ a i hD hA (le_refl (1:ℝ)) hd hp

open Pressure.Grid (canvas)
open Footprint (SeedPair)
variable {kit : Atlas.Column.Kit X.F u Δ η} {f : Atlas.Column.Selected X kit}
    {μ : ℝ} (j : SeedPair M sp f μ) {B : ℝ} (ha : 0 ≤ B)

theorem start_cell (hv : Visible j w.configured.geometry w.configured.size (dimension X.o η v))
    (x : Cell n → U) (T : Finset (Cell n)) :
    (canvas n ha).atSet ℝ (fun _ => W) T
      (start j w.configured.geometry w.configured.size m₀ (dimension X.o η v) ha x) ∈
      w.space m₀ a T := by
  rw [w.height] at hv ⊢
  exact start_mem j w.configured.geometry w.configured.size m₀ t.δ ha x hv S P′ T

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Measurement
end
