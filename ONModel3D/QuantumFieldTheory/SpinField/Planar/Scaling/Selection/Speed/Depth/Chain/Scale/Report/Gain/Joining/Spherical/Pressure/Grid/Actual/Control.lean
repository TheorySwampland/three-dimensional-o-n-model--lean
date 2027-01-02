module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Tower.Silent

/-! The very same forward map sees the recovered signal. Uniformly small
reconstruction error is absorbed before the sum over the children. -/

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

include hy in
theorem vanish (i : Cell (n*b)) :
    (P₁) {i} (Spherical.Projection.Carrier.total (Y i) - (u₁.part i).packet (r₂) f) = 0 := by
  obtain ⟨B,hB⟩ := h.external
  refine q.w.silent g i _ (Hard.Matches.silent hB (q.w.fine g).pos
    (q.w.fine g).radius q.w.configured.ready.fit ?_ ((u₁.part i).carried (r₂) q.room f)
    (hy.test i))
  exact Carried.of_fixed (Coupling.supported_total (S) (P₁) (hy.compatible i))

include hy in
theorem signal (i : Cell (n*b)) (hε : 0 ≤ ε) (hf : Hard.Small ε f) :
    ‖X.m.Q (Y i).1.1‖ ≤ ξ*(P*ε*scale (n*b) t.δ) + probe₀ * Hard.Control.price M * ε *
      scale (n*b) t.δ := by
  refine Hard.Control.signal X ((P₁) {i}) _ _ (q.vanish g h hy i)
    (h.accurate g _ _ (hy.compatible i)) (hy.bound i) h.cost.loss ?_
  exact Hard.Control.paid (u₁.part i) (r₂) ((P₁) {i})
    (Coupling.lookup_bound X (q.w.outlet g) q.w.price.pos (abs_nonneg _) {i})
    le_rfl hε hf

include hy in
theorem cell_bound (i : Cell (n*b)) (hε : 0 ≤ ε) (hf : Hard.Small ε f) :
    ‖(Y₁) i‖ ≤ Hard.Control.allowance (power₀) (probe₀ * Hard.Control.price M)
      P ξ b n Δ d t.δ ε := by
  have hh : (b:ℝ) = X.F.ratio.val^(m+1) := by rw [q.w.steps,q.w.record.ratio]
  let ψ : Convolution.Space M (1/(n:ℝ)) →ₗ[ℝ] ℝ := 0
  exact Hard.Control.forward X ((q.recorded g a ψ).law i) h.decay h.negative hh _
    (hy.odd i) (hy.bound i) (q.signal g h hy i hε hf)

def merge (Y : Cell (n*b) → W) (j : Cell n) :=
  ∑ i : Digit b, q.w.forward g a (child j i) (Y (child j i))

include hy in
theorem merge_bound (hε : 0 ≤ ε) (hf : Hard.Small ε f) (j : Cell n) :
    ‖q.merge g a Y j‖ ≤ P*ε*scale n t.δ :=
  Hard.Control.children h.cost h.rate g.pos hε _ fun i => q.cell_bound g a h hy
    (child j i) hε hf

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
