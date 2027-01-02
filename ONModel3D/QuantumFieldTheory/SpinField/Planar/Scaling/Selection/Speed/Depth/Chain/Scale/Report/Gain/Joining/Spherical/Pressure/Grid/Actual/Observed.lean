module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Instant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Regroup

/-! The singleton placement on the actual pressure layer recovers the
unscaled graph packet. Every other active support reads zero. -/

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

include ha in
theorem origin_mem (u₀ : Division n) (f : SpinTest 2) :
    q.origin g a h u₀ f ∈ (q.level g a ha).states z.ha := by
  have hi := q.initial_ray g a ha h u₀ (apply_nonneg _ _) (Hard.test_small f)
  rw [origin_apply,Hard.fill_apply]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
    Grid.put_supported _ _ (hi.compatible i))

theorem origin_single (u₀ : Division n) (f : SpinTest 2) (i : Cell n) (r : ℝ) :
    Reading.unscale M r g.pos b z.p z.k {i}
      (Record.coordinate {i} (q.origin g a h u₀ f)) =
    Convolution.lift M (r₁).pos r ((u₀.part i).packet (r₁) f) := by
  have he : Spherical.Projection.Price.weight b z.p (4*z.k) ({i} : Finset (Cell n)).card =
      Real.exp (4*z.k:ℝ) := by
    rw [card_singleton,Spherical.Projection.Price.weight,Spherical.Projection.Price.extra,
      ite_eq_right (by decide : ¬(2:ℕ) ≤ 1),Nat.cast_one,mul_one,mul_one]
  rw [origin_apply,map_smul,Hard.fill_one,Reading.unscale,LinearMap.smul_apply,
    LinearMap.comp_apply,he]
  change _ • Convolution.lift M (r₁).pos r (Spherical.Projection.Carrier.total (Real.exp (4*z.k:ℝ) •
    q.instant g a h u₀ f i)) = _
  rw [map_smul,instant_read,map_smul,inv_smul_smul₀ (Real.exp_pos _).ne']

theorem origin_sum (u₀ : Division n) (f : SpinTest 2) (r : ℝ)
    (φ : Convolution.Space M r →ₗ[ℝ] ℝ) :
    (board X z g.pos φ).layer.Z (q.origin g a h u₀ f) =
      ∑ s ∈ univ.powerset, φ (Reading.isolate (Geometry.contact n _ z.ha)
        (fun i => Convolution.lift M (r₁).pos r ((u₀.part i).packet (r₁) f)) s) := by
  have hw : Reading.Measures (board X z g.pos φ) z.budget.charge.positive z.p z.D z.k φ :=
    fun _ => rfl
  refine hw.singletons _ _ (fun _ => q.origin_single _ _ _ _ _ _ _) ?_
  intro i _ hi
  rw [origin_apply,map_smul,Hard.fill_many _ _ hi,smul_zero]

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
