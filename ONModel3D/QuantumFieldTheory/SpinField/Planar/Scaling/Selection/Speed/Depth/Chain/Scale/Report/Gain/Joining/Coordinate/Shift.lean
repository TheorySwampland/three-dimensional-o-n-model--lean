module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Neighborhood
import Mathlib.Tactic.Ring

/-! The physical sector is cut at energy three. Its inverse
dilation is contractive in its own Hilbert norm, and every
eigenreading has the exact single-block multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Stress.Insertion.Radial (Eigen)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field.Low (Observation)
open Joining.Lifting.Change (Rate)

variable [FiniteDimensional ℝ W] [FiniteDimensional ℝ F]
    (h : Sector W 3) (s : Data Q K Δ) (e : W ≃ₗ[ℝ] F)

omit [FiniteDimensional ℝ F] in
theorem shift_value (hB : 1 < B) (z : F) :
    e.symm ((h.action s hB).shift e z) = (h.action s hB).move (e.symm z) :=
  e.symm_apply_apply _

omit [FiniteDimensional ℝ F] in
theorem shift_rate (hB : 1 < B) : Rate e.symm ((h.action s hB).shift e) 0 := by
  intro z
  have ht := (h.action s hB).backward s hB h.low (e.symm (((h.action s hB).shift e).symm z))
  rw [← shift_value,LinearEquiv.apply_symm_apply,sub_self,Real.rpow_zero] at ht
  rwa [Real.exp_zero]

theorem shift_eigen {m : ℕ} (hb : 1 < (width m:ℝ))
    {d : ℝ} {w : Hall K Δ} (hw : Eigen (magneticExtension K) Δ d w) (z : F) :
    test e w ((h.action s hb).shift e z) = Observation.factor m d * test e w z := by
  rw [test_apply,test_apply,shift_value,(h.action s hb).law,real_inner_smul_left,
    radial,flow_symm s.conformal s.bounded (Spherical.unit_inv hb),hw _ (Spherical.unit_inv hb),
    real_inner_smul_right,Real.inv_rpow (zero_lt_one.trans hb).le,Observation.factor]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
