module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Last.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Pad

/-! The physical step and the terminal polynomial now have the exact
types consumed by the pressure construction. The inlet is the measured
child space and the outlet is the choice made at the next depth. -/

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

local notation "ψ" => q.reading g₀ c

def edge (hm : m₀ ∣ n) :
    Balance.Edge
      (q.slice (q.w.fine g) (q.w.outlet g) (q.w.natural g) (ψ))
      (q.slice g a ha (ψ)) R C₁ L :=
  Grid.Orbit.Observed.edge (s := q.step g a (ψ)) (φ := ψ)
    (u := q.before g) (y := q.level g a ha) (f := σ₀)
    (hc := commute X z (q.w.fine g).pos (ψ)) (hd := commute X z g.pos (ψ))
    (q.observe g a ha g₀ c hm) (q.mirrored g a ha (ψ)) (q.parity g a ha (ψ))
    (q.linear g a (ψ))

variable (a₀ : Registration.Patch.Outlet M K (X.m.a*X.F.ratio.val^3)
    (Registration.Patch.sizeFee F book θ C M) s m₀)
    (ha₀ : Coupling.Natural (Coupling.sectionMap X sp) (Coupling.lookup X a₀))
    (h₀ : ∀ w : Flow.Family, w.1 = 0 → Mark.moment t.L w = 1)
    (hw : Last.price m₀ z.ha B = z.W₀)

open Acceleration.Scalar (Hull embed)

include h₀ hw in
theorem terminal :
    let x := board X z g₀.pos (ψ)
    Terminal.Control (Last.polynomial M c.table b z.p z.k) (embed (Body m₀ z.ha (W)))
      x.layer.Z x.layer.sign R R C₁ L (x.layer.count+z.pad) := by
  let x := board X z g₀.pos (ψ)
  have hh : Reading.Measures x z.budget.charge.positive z.p z.D z.k (ψ) := fun _ => rfl
  exact Last.control M c.table b z.p z.k z.budget.charge.power c.norm (q.symm g₀ c)
    (q.unit g₀ c h₀) (q.unchanged g₀ c) (f := σ₀) Coupling.spin_total hh rfl
    z.budget.radius z.budget.small (by rw [hw]; exact z.budget.near)
    z.pad z.budget.volume z.budget.terminal ((le_max_left ..).trans z.budget.charge.slope)

def finish : Balance.EndPoint ((q.slice g₀ a₀ ha₀ (ψ)).pad z.pad) R C₁ L where
  «E» := Hull (Body m₀ z.ha (W))
  f := Last.polynomial M c.table b z.p z.k
  ι := embed _
  B := R
  control := q.terminal g₀ c h₀ hw

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
