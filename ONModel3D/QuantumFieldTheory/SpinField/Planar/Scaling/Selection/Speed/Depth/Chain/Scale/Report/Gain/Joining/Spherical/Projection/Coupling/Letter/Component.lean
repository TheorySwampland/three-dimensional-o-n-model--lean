module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Letter.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Orientation.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Sample

/-! Pull back the microscopic reading to any signed low band.
The spatial permutation and the exponential weight act at the physical cell. -/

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

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000

open Reference.Locality (weight)

theorem mirror (x : Y → U) (i : Z) :
    read j k s N x (s.pair N i) =
      read j k s N (Projection.Orientation.low (s.width N) U x) i := by
  funext a
  rw [read_eq,read_eq,s.pair_eq]
  rfl

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (A : V →L[ℝ] low Q Δ p)

def component (i : Z) (a : I) : (Y → V) →L[ℝ] ℝ :=
  (amount j k a).comp (A.comp (ContinuousLinearMap.proj (L i)))

theorem component_eq (x : Y → V) (i : Z) (a : I) :
    read j k s N (Projection.bundle (fun _ => A) x) i a =
      component j k s N A i a x := rfl

theorem component_bound (hA : ‖Projection.bundle (fun _ : Y => A)‖ ≤ 1) (i : Z) (a : I) :
    ‖component j k s N A i a‖ ≤ fee j k := by
  refine ContinuousLinearMap.opNorm_le_bound _ (fee_pos j k).le fun x => ?_
  rw [← component_eq,Real.norm_eq_abs]
  let B := Projection.bundle (fun _ : Y => A)
  have hb : ‖B x‖ ≤ ‖x‖ := (B.le_of_opNorm_le hA x).trans_eq (one_mul _)
  exact (read_bound j k s N (B x) i a).trans (mul_le_mul_of_nonneg_left hb (fee_pos j k).le)

theorem component_mirror (i : Z) (a : I) (x : Y → V) :
    component j k s N A (s.pair N i) a x =
      component j k s N A i a (Projection.Orientation.low (s.width N) V x) := by
  change amount j k a (A (x (L (s.pair N i)))) = _
  rw [s.pair_eq]
  rfl

theorem component_weight (τ : ℝ) (i l : Z) (a : I) (x : Y → V) :
    component j k s N A i a (Reference.Locality.weight (V := fun _ => V)
      (Projection.rate (s.width N) τ (s.radius N) (s.center N l)) x) =
      Real.exp (Pressure.shift s τ N i l) • component j k s N A i a x := by
  have he : Projection.rate (s.width N) τ (s.radius N) (s.center N l) (L i) =
      Pressure.shift s τ N i l := by
    rw [Projection.rate,Pressure.shift,mul_div_assoc]
    rfl
  change amount j k a (A (Real.exp (Projection.rate (s.width N) τ (s.radius N)
    (s.center N l) (L i)) • x (L i))) = _
  rw [he,map_smul,map_smul]
  rfl

end Coupling.Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
