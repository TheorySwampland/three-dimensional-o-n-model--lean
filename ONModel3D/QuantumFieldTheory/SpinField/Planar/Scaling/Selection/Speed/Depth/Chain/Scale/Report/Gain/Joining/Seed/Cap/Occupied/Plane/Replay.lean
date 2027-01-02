module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Mode.Formula
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Prepared

/-! Use the exact normalized kernel at zero additional width in the registration estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Critical
open Network.Eliminate (low Label averaged realize)
open Letter.Packet.Field.Annulus.Symmetry (fixedEigen sector)
open Equator.Rigid (normalizedKernel)
open Spherical.Moment (Exchangeable)
open Calibration.Parent.Seed.Orbit (entry_bound)
open scoped Classical

variable {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Q : FieldLaw 2} {Δ : ℝ} {sp : Spectrum Q Δ} {P : ℝ} [FiniteDimensional ℝ (low Q Δ P)]
    {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {q : OrthonormalBasis ι ℝ (sector sp.system sp.orthogonal P)}
    {r : ℕ} {y : OrthonormalBasis (Fin r) ℝ (fixedEigen sp.system sp.orthogonal 3)}
    {a b L : ℝ} {β j : ℕ} {c : κ → Label a b →₀ ℝ}
    {v : κ → Mobius.Table.Outside →₀ ℝ} {price : ℝ}
    (t : Grade.Template sp e q y a b L β j c v price)

set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

def cold : Wide := ⟨0,le_rfl,zero_le_one⟩

def zeroSample (η : Wide) :
    Grade.Raw t.gain t.book η (max 1 ‖t.gain.sheet‖) ‖matrix t‖ Δ where
  K := normalizedKernel Q
  δ := Δ
  exchangeable := permute sp
  conformal := Stress.Fixed.Gap.Screen.Mode.magnetic_conformal sp.system.geometry.conformal
  continuous := fun n l x hx => (sp.system.geometry.continuous n l x hx).continuousWithinAt
  close := ⟨sub_le_self _ zero_le_one,le_add_of_nonneg_right zero_le_one⟩
  D := (matrix t).toLinearMap
  right := right t
  bound := Calibration.Parent.Seed.Orbit.entry_bound (matrix t)
  x := t.frame.slice t.gain.sheet η.width
  printed := printed t η
  paid := by rw [t.frame.put_slice]

theorem unamplified (η : Wide) :
    Spherical.Mixed.Magnetic.mark t.gain cold ≤ Spherical.Mixed.Magnetic.mark t.gain η :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr η.nonneg)
    (div_pos (markPrice_pos t.frame.ratio.property) (zero_lt_one.trans_le t.gain.one)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
