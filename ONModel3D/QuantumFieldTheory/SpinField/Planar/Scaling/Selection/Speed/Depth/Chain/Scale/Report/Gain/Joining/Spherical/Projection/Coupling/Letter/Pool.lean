module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Apart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Distinct initial cells occupy disjoint protected caps.
The pooled graph is both admissible in the pressure model and clear at the north pole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Letter

open Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Registration (Model)
open Footprint (SeedPair)
open Atlas (Cell Resolution)
open Atlas.Column (Index)
open Mark.Orbit (push)
open scoped Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ₀ : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] {F : Frame κ} {M : Model F}
    {X : Supply κ Q Δ p d u η} {t : Atlas.Column.Kit X.F u Δ η}
    {c : Atlas.Column.Selected X t} {sp : Spectrum Q Δ}
    (j : SeedPair M sp c σ₀) (k : ℕ) (s : Resolution) (N : ℕ)

local notation "U" => low Q Δ p
local notation "I" => Index Q Δ p
local notation "Y" => Cell (s.width N)
local notation "Z" => Fin (s.count N)
local notation "R" => Micro.action sp p j.scale
local notation "L" => (Atlas.number (s.width N))

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000

open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)
open Network.Flow.Slot (Local)
open Atlas.Column (windowRadius)
open Mixed (Graph)
open Mark (Leg word token)
open QFTInfra.Foundation (Point radius)

variable {K : ℝ} (hscale : σ₀ = (128*K)⁻¹) (g : Arm.Geometry M K)
    (l : Patch.Mesh M K (s.width N)) (i : Fin (s.count N))
    (w : Local X.F u)

local notation "ρ" => (l.pitch g)
local notation "x₀" => L i

open Finset

variable (S : Finset (Fin (s.count N))) (y : ↥S → Local X.F u)

local notation "bundle" => (fun r : ↥S => mountedGraph j g l (L r.val) (y r))

local notation "capRate" => (s.room N/M.radius)
local notation "cell" => (fun i : ↥S => ({L i.val} : Finset Y))

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem apart (M : Model F) : M.Apart Cell.center (s.room N/M.radius) cell := by
  intro a b hab x hx y hy
  rw [mem_singleton.mp hx,mem_singleton.mp hy,mul_div_cancel₀ _ M.radius_pos.ne']
  have hn : L a.val ≠ L b.val := fun h => hab (Subtype.ext ((L).injective h))
  unfold Atlas.Resolution.room
  linarith only [Atlas.Cell.separate _ _ hn,Atlas.gap_pos (s.width_pos N)]

include hscale

theorem pooled_cap (he : K = 4*M.radius) (hy : ∀ i, Plain (y i).val) :
    M.Valid Cell.center capRate (univ : Finset (Cell (s.width N))) (pool bundle) :=
  Model.combine (g := bundle) (t := cell) (fun i => cap_valid j s N hscale g l i.val (y i) he (hy i))
    (apart s N S M) (fun _ => subset_univ _)

theorem pooled (he : K = 4*M.radius) (hy : ∀ i, Plain (y i).val) :
    M.Valid Cell.center (1/(s.width N:ℝ)) (univ : Finset (Cell (s.width N))) (pool bundle) := by
  refine Model.recenter (pooled_cap j s N hscale g l S y he hy)
    (fun i _ => ⟨i,mem_univ _,?_⟩)
  rw [dist_self,zero_add,mul_div_cancel₀ _ M.radius_pos.ne']
  refine le_trans ?_ (mul_le_mul_of_nonneg_right g.large
    (show 0 ≤ 1/(s.width N:ℝ) by positivity))
  rw [Atlas.Resolution.room,Atlas.gap,mul_comm 2 (s.width N:ℝ),← div_div]
  linarith only [show 0 ≤ (1:ℝ)/(s.width N:ℝ) by positivity]

theorem pooled_clear : Patch.Cut.OpenAt M Atlas.north (pool bundle) := by
  intro i
  obtain ⟨⟨a,t⟩,rfl⟩ := (position bundle).surjective i
  rw [pool_final,pool_point]
  exact clear j s N hscale g l a.val (y a) t

end Coupling.Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
