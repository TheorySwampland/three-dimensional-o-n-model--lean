module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Entry.Estimate

/-! Apply the local support budget to the genuine microscopic carrier.
The odd perturbation is bounded even in a spatially weighted norm. -/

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

variable {ξ₀ W₀ δ r₀ e : ℝ}
    (hs : Entry.Small z.ha (Entry.residual f z.ha b z.p z.k
      (Coupling.start j q.w.configured.geometry q.w.configured.size g t.δ z.ha)) W₀ δ R)

local notation "p₁" => hs.differential (T₁) (S) (P₁) b z.p z.k
local notation "U₁" => q.input j g f o₁
local notation "Γ" => Entry.charge b z.p z.k z.D * W₀
local notation "H₁" => Coupling.price_lookup X (S) q.price o₁ (abs_nonneg _)

namespace Config

def slope (x : Y) := (J₁) + (p₁).D x

local notation "D₁" => q.slope j g f o₁ hs

variable (hp : 0 ≤ p) (hW : 0 ≤ W₀)
    (hδ : Entry.Margin z.ha ξ₀ (Entry.charge b z.p z.k z.D * W₀) R C₁ δ r₀ e)

local notation "cost" => Signed.Data.Normal.isometry (Coordinate.normal sp hp)
local notation "room" => z.budget.charge

include hp hW hδ

theorem regular :
    Reference.Tuning.Regular (U₁) (D₁) R C₁ :=
  hs.regular (T₁) (S) (P₁) b z.p z.k (cost) (room).positive (room).power
    (room).minimum (H₁) hW hδ g.pos (J₁)

include hs in
theorem source_small : ‖(U₁) 0‖ ≤ e :=
  hs.value (T₁) (S) (P₁) b z.p z.k (cost) (room).positive (room).power
    (room).minimum (H₁) hW hδ g.pos (J₁)

theorem slope_small : ‖(D₁) 0 - (J₁)‖ ≤ e/2 :=
  hs.initial (T₁) (S) (P₁) b z.p z.k (cost) (room).positive (room).power
    (room).minimum (H₁) hW hδ g.pos (J₁)

theorem slope_weight {x : Y} (hx : ‖x‖ ≤ r₀)
    {v : Cell n → ℝ} (hv : Grid.Local.Valid z.ha v) (y : Y) :
    ‖(canvas n z.ha).change (fun _ => W) v (((D₁) x - (J₁)) y)‖ ≤
      C₁*r₀ * ‖Reference.Locality.weight v y‖ :=
  hs.located (T₁) (S) (P₁) b z.p z.k (cost) (room).positive (room).power
    (room).minimum (H₁) hW hδ g.pos (J₁) hx hv y

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
