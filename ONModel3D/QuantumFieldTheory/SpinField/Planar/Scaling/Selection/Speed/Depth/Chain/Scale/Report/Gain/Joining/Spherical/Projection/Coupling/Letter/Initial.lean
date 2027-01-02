module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Mount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Original.Physical

/-! The corrected source reads the original array. In the actual
one-site representation its sole scalar prefactor is the storage discount. -/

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

open Letter.Period.Magnetic (N)
open Network.Flow.Slot (Local)
open Mixed (Graph)
open Equator.Rigid (normalizedLaw)

theorem polynomial (hη : 0 < η.val) (x : Y → U) :
    c.initial s N (fun S => Atlas.Original.initialTable X s N S sp hη) (source j k s N x) =
      ((c.instrument s sp.system.normalized).grid N).polynomial (normalizedLaw Q)
        (read j k s N x) :=
  Atlas.Original.polynomial X s N sp hη c (source j k s N x)

variable {K δ : ℝ} (g : Registration.Arm.Geometry M K) (he : K = 4*M.radius)
    (l : Registration.Patch.Mesh M K (s.width N)) (i : Fin (s.count N))

theorem evaluate (x : Y → U) (hv : Visible j g he δ)
    (q : Table.Map (Local X.F u)) (T : Table.Map Graph)
    (h : ∀ w : Local X.F u, Plain w.val →
      Letter.Period.Magnetic.N.eval _ (Slot.point η w) q =
        Letter.Period.Magnetic.N.eval _ (((σ₀/j.a.val)^δ)^w.val.1 •
          M.raw (1/((s.width N):ℝ)) (mountedGraph j g l (L i) w)) T) :
    Letter.Period.Magnetic.N.eval _ (c.injection δ (source j k s N x i)) q =
      discount k * Letter.Period.Magnetic.N.eval _ (Carrier.total (initial j g he l (L i) δ (x (L i)))) T := by
  rw [source_eq,input_eq,map_smul,map_smul,_root_.smul_apply,smul_eq_mul]
  exact congrArg (discount k * ·)
    (initial_read j g he l (L i) (x (L i)) (hv.exact_letter ..) q T h)

end Coupling.Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
