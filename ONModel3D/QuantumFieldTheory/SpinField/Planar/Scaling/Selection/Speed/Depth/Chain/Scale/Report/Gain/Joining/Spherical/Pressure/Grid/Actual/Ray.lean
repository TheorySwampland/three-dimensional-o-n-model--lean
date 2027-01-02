module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Control.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Matches
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Accurate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The exact one-leg trajectory remembers a common division, its
separated tests, and where the original physical input was nonzero. -/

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
local notation "W" => Spherical.Projection.Carrier.Common E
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

open Hard (Division Disk Admissible)
open Pressure.Hard.Control (scale)
open Pressure.Convolution (Carried)
open Pressure.Convolution.Raw (Priced)
open QFTInfra.Foundation (Point)
open Atlas.Cell (Digit child)
open Mark (negative)
open Mark.Orbit (push)

variable {D P ξ ε : ℝ} {f : SpinTest 2}

local notation "σ" => (1/(n:ℝ))
local notation "ρ" => (1/((n*b:ℕ):ℝ))
local notation "cost₀" => Coupling.coefficient X (S) M K (H) s C₀
local notation "power₀" => Hard.Control.motionFee X (cost₀) D
local notation "probe₀" => (‖Spherical.Projection.Stream.coordinate X.m‖ *
    Registration.Patch.capCost M K (τ₀) (H) s)

structure Charge (D P ξ : ℝ) : Prop where
  external : ∃ B : ℝ, ∀ {I : Type} (x : I → Atlas.Space) (w : Finset I),
    Priced t M x (1/M.radius) w B
  accurate : q.w.Accurate ξ
  negative : ∀ x, X.m.Q (push negative x) = Coordinate.spin sp p (X.m.Q x)
  decay : Hard.Control.Odd X sp D
  cost : Hard.Control.Small (Hard.Control.motionFee X (cost₀) D) (probe₀ * Hard.Control.price M) P ξ
  base : z.D * Hard.Control.price M ≤ P
  rate : Hard.Control.Rate b (Hard.Control.motionFee X (cost₀) D) Δ d t.δ
  loss : Hard.shift M ≤ 1/4

include q in
theorem room : 5 ≤ M.radius := by
  linarith only [q.w.size,q.w.configured.size]

variable (h : q.Charge D P ξ)

include h g in
theorem permitted : Hard.Admissible M σ t.δ := by
  have hp : 0 < σ := Grid.Reading.step_pos g.pos
  refine ⟨hp,?_,h.loss,q.w.small.1,h.rate.upper⟩
  exact (mul_le_mul_of_nonneg_right ((by norm_num : (4:ℝ) ≤ 5).trans q.room) hp.le).trans g.radius

structure Ray (ε : ℝ) (f : SpinTest 2) (u₀ : Division n)
    (Y : Cell n → Spherical.Projection.Carrier.Common (Mass X.F u)) : Prop where
  compatible : ∀ i, Y i ∈ q.w.space g a {i}
  odd : ∀ i, (σ₀) (Y i) = -Y i
  test : ∀ i, Hard.Matches M t i (Spherical.Projection.Carrier.total (Y i))
    ((u₀.part i).packet (q.permitted g h) f)
  bound : ∀ i, ‖Y i‖ ≤ P*ε*scale n t.δ
  near : ∀ i, Y i ≠ 0 → ∃ x : Point 2, f x ≠ 0 ∧ dist (Atlas.embed x) i.center < 4*σ

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
