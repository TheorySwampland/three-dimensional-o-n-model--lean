module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Graph.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Flow

/-! The measured high template gives the common child
distribution on the actual odd grid. Its inner graph section
may be chosen separately for the microscopic menu. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Critical Network Network.Flow Network.Flow.Slot
open Calibration.High (Supply)
open Network.Eliminate (low)
open Equator.Rigid (normalizedKernel)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped RealInnerProductSpace
variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "E" => Mass X.F u
local notation "U" => low Q Δ p
local notation "B" => X.F.ratio.val

theorem model : Graph.Model (K := normalizedKernel Q) (Δ := Δ) X.m X.k :=
  ⟨X.dilation,X.valid.linear,X.valid.geometry,X.valid.prints,⟨X.o,X.stable,X.row⟩⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
theorem array {n l : ℕ} {r K : ℝ} (hw : (width l:ℝ) = B^n) (hr : |r| ≤ 1/6)
    {J : U →L[ℝ] E} (hJ : ∀ y, X.m.Q (J y) = y) (hK : 1 ≤ K) (hb : ‖J‖ ≤ K) :
    ∃ a : Child X.m (Letter.Period.Magnetic.Packing.Grid l) (B^n) K (Module.finrank ℝ U),
      a.J = J ∧ ∀ j x, a.step j x = Shift.lifted (m := X.m) l r j x := by
  refine Shift.actual (m := X.m) (J := J) ?_ hw hr hJ hK hb
  refine Shift.common_flag (m := X.m) (model X).finite ?_ ?_
  · intro x y
    rw [X.dilation]
    exact Stress.Insertion.Radial.flow_symm X.valid.geometry.conformal X.valid.geometry.bounded
      ⟨inv_pos.mpr X.F.ratio.property,inv_le_one_of_one_le₀ X.F.ratio_ge⟩ x y
  intro x y
  rw [X.inclusion]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
