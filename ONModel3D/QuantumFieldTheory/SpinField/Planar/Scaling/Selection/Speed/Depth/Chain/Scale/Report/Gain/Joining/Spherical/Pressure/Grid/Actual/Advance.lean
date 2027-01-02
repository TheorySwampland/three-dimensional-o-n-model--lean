module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Instant

/-! Advance one exact ray. The graph component is compared to the merged
genuine integral by the same separated tests used for the pressure law. -/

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

variable {u₁ : Division (n*b)}
    {Y : Cell (n*b) → Spherical.Projection.Carrier.Common (Mass X.F u)}
    (hy : q.Ray (q.w.fine g) (q.w.outlet g) h ε f u₁ Y)
local notation "Y₁" => fun i => q.w.forward g a i (Y i)

include hy

theorem merge_test (j : Cell n) : Hard.Matches M t j (Spherical.Projection.Carrier.total (q.merge g a Y j))
    (((u₁.up g.pos (le_trans (by decide) z.budget.charge.scale)).part j).packet (r₁) f) := by
  obtain ⟨B,hB⟩ := h.external
  rw [merge,map_sum]
  refine Hard.Matches.step hB g.pos (le_trans (by decide) z.budget.charge.scale) q.room g.radius q.w.configured.ready.fit
    u₁ (r₁) (r₂) (fun w => Spherical.Projection.Carrier.total (Y (child j w)))
    (fun w => Spherical.Projection.Carrier.total ((Y₁) (child j w))) (fun _ => hy.test _) ?_ ?_
  · intro w O V Z hO hh
    exact q.w.external g a (child j w) (Y (child j w)) hO hh (hy.compatible _)
  intro w g' hg
  have hh := Unroll.tight_parent (q.w.link g) hg
  rwa [Cell.parent_child] at hh

include ha in
theorem merge_ray (hε : 0 ≤ ε) (hf : Hard.Small ε f) :
    q.Ray g a h ε f (u₁.up g.pos (le_trans (by decide) z.budget.charge.scale)) (q.merge g a Y) := by
  refine ⟨fun j => ?_,fun j => ?_,q.merge_test g a h hy,q.merge_bound g a h hy hε hf,
    fun j hj => ?_⟩
  · refine Submodule.sum_mem _ fun i _ => ?_
    have hc := q.w.carry g a (child j i) _ (hy.compatible _)
    rwa [Cell.parent_child] at hc
  · rw [merge,map_sum,← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by rw [← q.w.internal g a _ _ ha,hy.odd,map_neg]
  by_contra h'
  apply hj
  refine sum_eq_zero fun i _ => ?_
  have hz : Y (child j i) = 0 := Classical.byContradiction fun he =>
    h' (Hard.Near.parent g.pos (le_trans (by decide) z.budget.charge.scale) (f := f) (j := j) (i := i) (hy.near _ he))
  rw [hz,map_zero]

theorem advance : (T₀).derivative (Hard.fill (n*b) z.ha (W) Y) =
    Hard.fill n z.ha (W) (q.merge g a Y) := by
  refine Hard.fill_step z.ha Y q.w.positive (T₀).derivative (q.w.forward g a) ?_
  intro i
  rw [Grid.Orbit.Step.point,(q.recorded g a φ).read,
    Hard.Control.centered X q.ev _ (hy.odd i),zero_smul,sub_zero]
  rfl

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
