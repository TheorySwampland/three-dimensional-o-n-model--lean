module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coordinate.Physical

/-! Fix the geometry and all analytic budgets once. Every measured
transition then uses the seed of the same lookup table and the same
unprojected signed space, at all depths. -/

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

structure Plan (M : Model F) (b : ℕ) (R C₁ L : ℝ) where
  width : ℝ
  ha : 0 ≤ width
  k : ℕ
  c : ℝ
  D : ℝ
  p : ℝ
  δ : ℝ
  γ : ℝ
  W₀ : ℝ
  Z : ℝ
  pad : ℕ
  budget : Grid.Orbit.Budget M b ha k c D p δ γ L W₀ R Z pad C₁

def reserve (M : Model F) (X : Supply κ Q Δ p d u η) :=
  max 1 (max ‖Letter.Period.Magnetic.Report.vacuum X.F u η‖ (Real.exp M.loss))

structure Config (X : Supply κ Q Δ p d u η) (sp : Spectrum Q Δ) (M : Model F)
    (K : ℝ) (s : Spacing) (t : Grade.Raw l book θ C A Δ) (v : Table.Map X.F.Tone)
    (m : ℕ) (C₀ : ℝ) (z : Plan M b R C₁ L) : Prop where
  w : Coupling.Tower.Measurement X sp M K s t v m b
  ev : Coordinate.Even X
  dim : 0 ≤ d
  vacuum : reserve M X ≤ z.c
  ready : Registration.Patch.Prepared X M K (Registration.Patch.sizeFee F book θ C M) s m v C₀
  price : Coupling.price X (Coupling.sectionMap X sp) M K
    (Registration.Patch.sizeFee F book θ C M) s C₀ ≤ z.D

namespace Config

variable {z : Plan M b R C₁ L} (q : Config X sp M K s t v m C₀ z)
    (g : Registration.Patch.Mesh M K n)
    (a : Registration.Patch.Outlet M K (X.m.a*X.F.ratio.val^3)
      (Registration.Patch.sizeFee F book θ C M) s n)
    {r : ℝ} (φ : Convolution.Space M r →ₗ[ℝ] ℝ)

include q in
theorem pay (n : ℕ) : ‖Coupling.empty M X.F u η n‖ ≤ z.c :=
  (Coupling.empty_bound M X.F u η n).trans ((le_max_right ..).trans q.vacuum)

include q in
theorem even (x : W) : Coupling.read X ((σ₀) x) = Coupling.read X x :=
  Coordinate.reversal X q.ev x.1.1

include q in
theorem cost (i : Cell (n*b)) :
    ‖q.w.forward g a i‖ ≤ z.D * (1 * Real.exp (M.toll z.width) * 2) :=
  q.w.unit g a i q.price z.ha le_rfl q.dim q.ready

def step :
    Step M (E) (U) n b z.ha z.k z.c z.D (allowance M b) z.p z.δ R z.Z 1 L C₁ :=
  z.budget.step φ (σ₀) (Coupling.read X) (Coupling.price_read X (S) q.price) q.even
    (Coupling.empty M X.F u η (n*b)) (q.pay _) g.pos (S) (Coupling.lookup X a)
    (q.w.forward g a) (Coupling.price_lookup X (S) q.price a (abs_nonneg _)) (q.cost g a)

theorem recorded : Chamber.Recorded X v (m+1)
    (Coupling.coefficient X (S) M K (H) s C₀) K (q.step g a φ) :=
  q.w.certify g a (q.step g a φ) q.ready (fun i => Grid.Orbit.scalar_one (Coupling.read X) i)
    rfl (fun _ => rfl)

theorem linear : ‖(q.step g a φ).combine.first‖ ≤ L-1 :=
  z.budget.charge.linear _ (q.cost g a)

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
