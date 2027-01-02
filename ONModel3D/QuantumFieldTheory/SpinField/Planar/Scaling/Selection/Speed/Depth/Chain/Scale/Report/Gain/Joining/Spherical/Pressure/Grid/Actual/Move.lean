module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Solution

/-! Transport along the exact subdivision equation. The true derivative
agrees with the one used to build the signed sheets, and the bound at a
nonzero background is valid with the original weights. -/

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

namespace Config

variable {z : Plan M b R C₁ L} (q : Config X sp M K s t v m C₀ z)
    (g : Registration.Patch.Mesh M K n)
    (a : Registration.Patch.Outlet M K (X.m.a*X.F.ratio.val^3)
      (Registration.Patch.sizeFee F book θ C M) s n)
    (ha : Coupling.Natural (Coupling.sectionMap X sp) (Coupling.lookup X a))
    {r : ℝ} (φ : Convolution.Space M r →ₗ[ℝ] ℝ)

local notation "P₁" => Coupling.lookup X (q.w.outlet g)
local notation "P₀" => Coupling.lookup X a
local notation "T₀" => q.step g a φ

open Pressure.Convolution.Raw (Priced)
variable {m₀ : ℕ} {B : ℝ}
    (g₀ : Registration.Patch.Mesh M K m₀)
    (c : Priced t M (Cell.center (n := m₀)) (1/(m₀:ℝ)) univ B)
local notation "r₀" => (1/(m₀:ℝ))

open Coupling.Tower.Measurement (castOutlet)
variable {j : ℕ} (g₁ : Registration.Patch.Mesh M K j)
    (a₁ : Registration.Patch.Outlet M K (X.m.a*X.F.ratio.val^3)
      (Registration.Patch.sizeFee F book θ C M) s j)
    (ha₁ : Coupling.Natural (Coupling.sectionMap X sp) (Coupling.lookup X a₁))
local notation "ψ" => q.reading g₀ c
local notation "x₁" => q.slice g₁ a₁ ha₁ (ψ)
local notation "x₀" => q.slice g a ha (ψ)

def move (e : j = n*b) (he : castOutlet e a₁ = q.w.outlet g) (hm : m₀ ∣ n) :
    Balance.Edge (x₁) (x₀) R C₁ L := by
  subst j
  change a₁ = q.w.outlet g at he
  subst a₁
  exact q.edge g a ha g₀ c hm

variable (e : j = n*b) (he : castOutlet e a₁ = q.w.outlet g) (hm : m₀ ∣ n)
local notation "edge₀" => q.move g a ha g₀ c g₁ a₁ ha₁ e he hm

theorem moved :
    (edge₀).step.derivative 0 = Chamber.transport z.ha e (q.step g a (ψ)).derivative := by
  subst j
  change a₁ = q.w.outlet g at he
  subst a₁
  rfl

def Weighted {n₀ j₀ : ℕ} {width : ℝ} (ha₀ : 0 ≤ width)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (R Z : ℝ)
    (D : Body j₀ ha₀ V → Body j₀ ha₀ V →L[ℝ] Body n₀ ha₀ V) : Prop :=
  ∀ {r τ : ℝ}, 0 ≤ τ → τ*width ≤ 1/8 → 0 < r → 1 ≤ r*n₀ →
    ∀ (y : Atlas.Space) {v : Body j₀ ha₀ V}, ‖v‖ ≤ R →
    ∀ u₀ : Body j₀ ha₀ V,
      ‖Terms.weight n₀ ha₀ V τ r y ((D v - D 0) u₀)‖ ≤
        Distance.price R (2*(2*Z)) * ‖v‖ * ‖Terms.weight j₀ ha₀ V τ r y u₀‖

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
private theorem step_bound {V Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {width c D p₁ δ Z H₁ : ℝ} {ha₀ : 0 ≤ width} {k : ℕ}
    (x : Step M V Y n b ha₀ k c D B p₁ δ R Z H₁ L C₁) :
    let I := (Grid.Orbit.spatial (n*b) ha₀ V).isometry
    let J := (Grid.Orbit.spatial n ha₀ V).isometry
    Weighted ha₀ R Z (Balance.mean I (Balance.push I J) x.combine.derivative) :=
  fun {_ _} ht hs hr hn y {_} hv u₀ => x.weighted ht hs hr hn y hv u₀

attribute [local irreducible] Terms.paired Geometry.source Cost.Stage.dispatch

theorem weighted :
    Weighted z.ha R z.Z
      (Balance.mean (x₁).flip (Balance.push (x₁).flip (x₀).flip) (edge₀).step.derivative) := by
  subst j
  change a₁ = q.w.outlet g at he
  subst a₁
  exact step_bound (q.step g a (ψ))

theorem pressure :
    (x₁).layer.pressure (edge₀).step.scalar.a =
      (e.symm ▸ ((q.step g a (ψ)).x.layer.pressure (q.step g a (ψ)).combine.scalar.a) :
        Body j z.ha (W) → ℝ) := by
  subst j
  change a₁ = q.w.outlet g at he
  subst a₁
  rfl

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
