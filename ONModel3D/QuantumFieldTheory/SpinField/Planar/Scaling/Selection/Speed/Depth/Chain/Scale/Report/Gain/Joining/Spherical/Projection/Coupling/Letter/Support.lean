module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Pool
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Support

/-! The initial signed graph measure is carried by its small cell cap,
not merely by the larger terminal registration support. -/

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

open Pressure.Convolution (Carried)
open Letter.Period.Magnetic (N)

include hscale in
theorem carried (he : K = 4*M.radius) {δ : ℝ} (hv : Visible j g he δ) (x : U) :
    Carried (M.Valid Cell.center (s.room N/M.radius) {x₀})
      (Carrier.total (initial j g he l x₀ δ x)) := by
  intro T hT
  have ht : ∀ z : Local X.F u, Plain z.val →
      Letter.Period.Magnetic.N.eval _ (Slot.point η z) (0 : Table.Map (Local X.F u)) =
        Letter.Period.Magnetic.N.eval _ (((σ₀/j.a.val)^δ)^z.val.1 •
          M.raw (1/((s.width N):ℝ)) (mountedGraph j g l x₀ z)) T := by
    intro z hz
    have hh := Carried.raw M (1/((s.width N):ℝ))
      (cap_valid j s N hscale g l i z he hz) T hT
    rw [map_zero,map_smul,_root_.smul_apply,hh,smul_zero]
  rw [← initial_read j g he l x₀ x (hv.exact_letter ..) _ T ht,map_zero]

end Coupling.Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
