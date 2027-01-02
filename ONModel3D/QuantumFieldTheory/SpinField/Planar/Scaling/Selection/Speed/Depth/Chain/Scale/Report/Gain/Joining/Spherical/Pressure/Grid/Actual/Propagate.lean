module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Orbit.Propagate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Pair

/-! Verify spatial and internal equivariance and physical support on
the actual measured step. The scalar subtraction uses the exact price
of the empty graph on the input mesh. -/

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

def level := fiber M X.m.a t.δ η (g.pitch q.w.configured.geometry) (S) (P₀) ha

def before := q.level (q.w.fine g) (q.w.outlet g) (q.w.natural g)

include ha in
theorem parity : Grid.Orbit.Sign.Parity (T₀) (σ₀) := by
  refine ⟨rfl,rfl,⟨Coupling.spin_total,?_,?_⟩,Coupling.spin_empty ..,
    Grid.Orbit.scalar_invariant (Coupling.read X) (σ₀) q.even⟩
  · exact offered_spin (S) (P₀) ha
  exact fun i y => (q.w.internal g a i y ha).symm

include ha in
theorem mirrored : Grid.Orbit.Mirrored (T₀) := by
  refine ⟨Grid.Orbit.paired _,Coupling.reflect_empty ..,?_,offered_mirror (S) (P₀) ha,?_⟩
  · exact Grid.Orbit.scalar_mirror (Coupling.read X) fun _ => rfl
  exact fun i y => (q.w.mirror g a i y ha).symm

theorem center (i : Cell (n*b)) (y : W) (hy : y ∈ (q.before g).space {i}) :
    Terms.centered (T₀).m {i} y ∈ (q.before g).space {i} := by
  have hh : (T₀).m.read {i} = Coupling.read X :=
    Grid.Orbit.scalar_one (Coupling.read X) i
  rw [Terms.centered,Carrier.scale,_root_.smul_apply,(T₀).take,hh]
  refine Submodule.smul_mem _ _ ?_
  exact Coupling.centered_mem X _ (S) (P₁) hy

theorem propagate : Grid.Orbit.Propagate (T₀) (q.before g) (q.level g a ha) := by
  refine ⟨Coupling.empty_total ..,Coupling.packets _,q.center g a φ,?_,?_⟩
  · exact fun i y hy => q.w.carry g a i y hy
  exact fun i y hy => (q.w.carried g a i y hy).mono fun _ hg => Reading.tight hg

end Config

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual
end
