module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Principal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Result

/-! Insert every Taylor component in the actual compatible fiber.
The linear letter is retained before projection in the physical carrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual

open Finset Network Network.Flow
open Atlas (Cell)
open Spherical.Projection
open Registration (Model)
open Slot (Mass)
open Network.Eliminate (low)
open Calibration.High (Supply)
open Critical (Spacing)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open Grid.Orbit (Step allowance)
open scoped Classical Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η θ : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {sp : Spectrum Q Δ}
    {F : Frame κ} {M : Model F} {K : ℝ} {s : Spacing}
    {n m b : ℕ} {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {C A : ℝ} {t : Grade.Raw l book θ C A Δ} {v : Table.Map X.F.Tone}
    {R C₁ L C₀ : ℝ}

set_option maxRecDepth 4096
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 180000

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "W" => Carrier.Common E
local notation "S" => Coupling.sectionMap X sp
local notation "τ₀" => (X.m.a*X.F.ratio.val^3)
local notation "H" => Registration.Patch.sizeFee F book θ C M
local notation "σ₀" => Coupling.spin (F' := X.F) (u := u)

open Footprint (SeedPair)
open Pressure.Geometry (active)
open Grid.Local (Separate Depends)

variable {μ : ℝ} {kit : Atlas.Column.Kit X.F u Δ η}
    {a : Atlas.Column.Selected X kit} (j : SeedPair M sp a μ)
    {z : Plan M b R C₁ L} (q : Config X sp M K s t v m C₀ z)
    (g : Registration.Patch.Mesh M K n)
    (f : Finset (Cell n) → (Cell n → low Q Δ p) → N Graph)

local notation "g₁" => q.w.configured.geometry
local notation "g₂" => q.w.configured.size
local notation "J₁" => Coupling.start j (g₁) (g₂) g t.δ z.ha
local notation "L₁" => Entry.principal z.ha b z.p z.k (J₁)
local notation "f₁" => Entry.residual f z.ha b z.p z.k (J₁)
local notation "Y" => (Cell n → low Q Δ p)

variable (o₁ : Registration.Patch.Outlet M K (X.m.a*X.F.ratio.val^3)
      (Registration.Patch.sizeFee F book θ C M) s n)
    (ho : Coupling.Natural (Coupling.sectionMap X sp) (Coupling.lookup X o₁))
    {r : ℝ}

local notation "P₁" => Coupling.lookup X o₁
local notation "T₁" => Coordinate.spin sp p
local notation "Θ₁" => Projection.bundle (fun _ : Cell n => T₁)
local notation "V₁" => Entry.store (T₁) (f₁) (S) (P₁) z.ha b z.p z.k
local notation "Σ" => Convolution.Space M r

namespace Config

def input (x : Y) : Body n z.ha (W) := (J₁) x + (V₁) x

local notation "U₁" => q.input j g f o₁
variable (hv : Coupling.Visible j q.w.configured.geometry q.w.configured.size t.δ)
    (hs : Entry.Split z.ha (Coordinate.spin sp p) M g.pos r R f)

include ho

theorem input_mirror (x : Y) :
    (Grid.Orbit.spatial n z.ha (E)).isometry ((U₁) x) = (U₁) (Orientation.low n (U) x) := by
  rw [input,input,map_add,Coupling.start_mirror,
    Entry.spatial_symmetry (T₁) (f₁) (S) (P₁) z.ha b z.p z.k ho]

include hv in
theorem input_spin (x : Y) :
    Grid.Orbit.Sign.action n z.ha (σ₀) ((U₁) x) = (U₁) ((Θ₁) x) := by
  rw [input,input,map_add]
  exact congrArg₂ (· + ·) (Coupling.start_spin j (g₁) (g₂) g t.δ z.ha hv x)
    (Entry.internal (T₁) (f₁) (S) (P₁) z.ha b z.p z.k ho (Coordinate.spin_twice sp p) x)

include hv hs in
theorem input_mem (x : Y) : (U₁) x ∈ (q.level g o₁ ho).states z.ha := by
  intro i hi
  exact hs.compatible_at (S) (P₁) b z.p z.k (J₁)
    (fun v i => Coupling.start_mem j (g₁) (g₂) g t.δ z.ha v hv (S) (P₁) i) hi x

omit ho
include hv hs in
theorem input_sum (φ : Σ →ₗ[ℝ] ℝ) (x : Y) (hx : ‖x‖ ≤ R+R) :
    (board X z g.pos φ).layer.Z ((U₁) x) =
      ∑ i ∈ univ.powerset, φ (Convolution.lift M (Reading.step_pos g.pos) r (f i x)) := by
  have h : Reading.Measures (board X z g.pos φ) z.budget.charge.positive z.p z.D z.k φ :=
    fun _ => rfl
  exact hs.partition (S) (P₁) b z.p z.k (J₁)
    (Coupling.start_spin j (g₁) (g₂) g t.δ z.ha hv)
    (Coupling.start_mirror j (g₁) (g₂) g t.δ z.ha) h hx

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
