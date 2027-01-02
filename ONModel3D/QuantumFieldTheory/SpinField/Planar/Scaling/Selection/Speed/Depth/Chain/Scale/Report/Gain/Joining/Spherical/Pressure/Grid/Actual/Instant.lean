module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Fill

/-! The microscopic magnetic source is the actual normal measure in
each chart. Its independently chosen windows may subsequently merge. -/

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

variable (h : q.Charge D P ξ)
local notation "r₁" => q.permitted g h
local notation "r₂" => q.permitted (q.w.fine g) h

def instant (u₀ : Division n) : SpinTest 2 →L[ℝ] (Cell n → W) :=
  ContinuousLinearMap.pi fun i => (enter (S) (P₀) {i}).comp ((u₀.part i).packet (r₁))

theorem instant_read (u₀ : Division n) (f : SpinTest 2) (i : Cell n) :
    Spherical.Projection.Carrier.total (q.instant g a h u₀ f i) = (u₀.part i).packet (r₁) f :=
  enter_read (S) (P₀) {i} _

include ha in
theorem initial_ray (u₀ : Division n) (hε : 0 ≤ ε) (hf : Hard.Small ε f) :
    q.Ray g a h ε f u₀ (q.instant g a h u₀ f) := by
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_,fun i => ?_,fun i hi => ?_⟩
  · exact enter_mem (S) (P₀) ((u₀.part i).carried (r₁) q.room f)
  · change (σ₀) (enter (S) (P₀) {i} _) = -enter (S) (P₀) {i} _
    rw [enter_spin (S) (P₀) ha]
    exact (congrArg (enter (S) (P₀) {i}) ((u₀.part i).odd (r₁) q.room f)).trans (map_neg _ _)
  · rw [instant_read]
    exact Hard.Matches.refl
  · exact Hard.Control.paid (u₀.part i) (r₁) (enter (S) (P₀) {i})
      ((enter_bound (S) (P₀) {i}).trans
        (Coupling.price_lookup X (S) q.price a (abs_nonneg _) {i}))
      h.base hε hf
  apply (u₀.part i).reach (r₁) f
  intro hz
  exact hi ((congrArg (enter (S) (P₀) {i}) hz).trans (map_zero _))

def origin (u₀ : Division n) : SpinTest 2 →L[ℝ] Body n z.ha (W) :=
  Real.exp (4*z.k : ℝ) • ((Hard.fill n z.ha (W)).comp (q.instant g a h u₀))

theorem origin_apply (u₀ : Division n) (f : SpinTest 2) :
    q.origin g a h u₀ f =
      Real.exp (4*z.k : ℝ) • Hard.fill n z.ha (W) (q.instant g a h u₀ f) := rfl

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
